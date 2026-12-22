module

public import Mathlib.Basic.Sign.Basic

/-!
# Covector Complexes (Complexes of Oriented Matroids)

This module establishes the foundational theory of covector complexes (COMs) over an arbitrary
ground type `E`, following Bandelt–Chepoi–Knauer: sign-vector composition, support, and separator
sets; the axioms of Face Symmetry `(FS)`, Strong Elimination `(SE)`, and Composition `(C)`; the
derivation of `(C)` from `(FS)`; topes, oriented matroids, simplicity, and separability;
reorientation invariance and transport; and canonical complexes and axiom-separation witnesses.

## Main declarations

- **Sign-vector operations**: `CovectorComplex.comp`, `CovectorComplex.support`,
  `CovectorComplex.separator`, `CovectorComplex.allPos`, `CovectorComplex.allNeg`,
  `CovectorComplex.singleNeg`, `CovectorComplex.IsFullSupport`,
  `CovectorComplex.IsFullSupport.mul_self_apply`, `CovectorComplex.IsFullSupport.mul_mul_self`.
- **Covector axioms**: `CovectorComplex.HasFaceSymmetry`, `CovectorComplex.HasStrongElimination`,
  `CovectorComplex.HasComposition`, `CovectorComplex.hasComposition_of_hasFaceSymmetry`,
  `CovectorComplex.neg_mem_of_zero_mem`.
- **Core carrier & predicates**: `CovectorComplex`, `CovectorComplex.instSetLike`,
  `CovectorComplex.composition`, `CovectorComplex.comp_mem`, `CovectorComplex.neg_comp_mem`,
  `CovectorComplex.topes`, `CovectorComplex.IsOrientedMatroid`, `CovectorComplex.IsSimple`,
  `CovectorComplex.IsSeparable`, `CovectorComplex.reorient` (with `reorient_reorient` and
  transport lemmas for `topes`, `IsOrientedMatroid`, `IsSimple`, and `IsSeparable`).
- **Canonical complexes & witnesses**: `CovectorComplex.univComplex`,
  `CovectorComplex.emptyComplex`, `CovectorComplex.minusComplex`,
  `CovectorComplex.directedCircuit`, `CovectorComplex.not_hasStrongElimination_antipodalTwo`.

## References

* Winfried Hochstättler, Sophia Keip, Kolja Knauer, *Kirchberger's Theorem for Complexes of
  Oriented Matroids*, arXiv:2112.03589 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace CovectorComplex

/-! ### 1. Sign-Vector Operations -/

section SignVectors

variable {E : Type*}

/-- Componentwise **composition** `X ∘ Y` of sign vectors `X, Y : E → SignType`, keeping nonzero
entries of `X` and filling zero entries of `X` from `Y`. -/
@[expose] def comp (X Y : E → SignType) : E → SignType :=
  fun e ↦ if X e ≠ 0 then X e else Y e

/-- Definitional unfolding of `CovectorComplex.comp`. -/
theorem comp_def (X Y : E → SignType) :
    comp X Y = fun e ↦ if X e ≠ 0 then X e else Y e := rfl

/-- Evaluation of `CovectorComplex.comp` at a coordinate `e`. -/
@[simp, grind =]
theorem comp_apply (X Y : E → SignType) (e : E) :
    comp X Y e = if X e ≠ 0 then X e else Y e := rfl

/-- On coordinates where `X e ≠ 0`, `comp X Y e` equals `X e`. -/
theorem comp_apply_of_ne_zero {X : E → SignType} (Y : E → SignType) {e : E} (hX : X e ≠ 0) :
    comp X Y e = X e := by
  simp [hX]

/-- On coordinates where `X e = 0`, `comp X Y e` equals `Y e`. -/
theorem comp_apply_of_zero {X : E → SignType} (Y : E → SignType) {e : E} (hX : X e = 0) :
    comp X Y e = Y e := by
  simp [hX]

/-- Associativity of sign-vector composition: `comp (comp X Y) Z = comp X (comp Y Z)`. -/
theorem comp_assoc (X Y Z : E → SignType) : comp (comp X Y) Z = comp X (comp Y Z) := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- Zero is a right identity for sign-vector composition. -/
@[simp, grind =]
theorem comp_zero (X : E → SignType) : comp X 0 = X := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- Zero is a left identity for sign-vector composition. -/
@[simp, grind =]
theorem zero_comp (X : E → SignType) : comp 0 X = X := by
  ext e
  simp

/-- Sign-vector composition is idempotent: `comp X X = X`. -/
@[simp, grind =]
theorem comp_self (X : E → SignType) : comp X X = X := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- Composing `X` with `-X` returns `X`. -/
@[simp, grind =]
theorem comp_self_neg (X : E → SignType) : comp X (-X) = X := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- Composing `X` with the negation of `comp X (-Y)` recovers `comp X Y`. -/
theorem comp_neg_comp_neg (X Y : E → SignType) : comp X (-comp X (-Y)) = comp X Y := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- Negation distributes over sign-vector composition. -/
theorem neg_comp (X Y : E → SignType) : -comp X Y = comp (-X) (-Y) := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- The **support** of a sign vector `X : E → SignType`: coordinates where `X e ≠ 0`. -/
@[expose] def support (X : E → SignType) : Set E := {e | X e ≠ 0}

/-- Definitional unfolding of `CovectorComplex.support`. -/
theorem support_def (X : E → SignType) : support X = {e | X e ≠ 0} := rfl

/-- Membership characterization for `CovectorComplex.support`. -/
@[simp, grind =]
theorem mem_support (X : E → SignType) (e : E) : e ∈ support X ↔ X e ≠ 0 := Iff.rfl

/-- Negation preserves the support of a sign vector. -/
@[simp, grind =]
theorem support_neg (X : E → SignType) : support (-X) = support X := by
  ext e
  simp

/-- The support of `comp X Y` is the union of the supports of `X` and `Y`. -/
@[simp, grind =]
theorem support_comp (X Y : E → SignType) : support (comp X Y) = support X ∪ support Y := by
  ext e
  by_cases hX : X e = 0 <;> simp [hX]

/-- The zero sign vector has empty support. -/
@[simp, grind =]
theorem support_zero : support (0 : E → SignType) = ∅ := by
  ext e
  simp

/-- A sign vector has support `Set.univ` iff every coordinate is nonzero. -/
theorem support_eq_univ_iff (X : E → SignType) : support X = Set.univ ↔ ∀ e, X e ≠ 0 := by
  simp [Set.eq_univ_iff_forall]

/-- The **separator** `S(X, Y)` of two sign vectors `X, Y : E → SignType`: coordinates where
`X` and `Y` take opposite nonzero signs. -/
@[expose] def separator (X Y : E → SignType) : Set E := {e | X e = -Y e ∧ X e ≠ 0}

/-- Definitional unfolding of `CovectorComplex.separator`. -/
theorem separator_def (X Y : E → SignType) : separator X Y = {e | X e = -Y e ∧ X e ≠ 0} := rfl

/-- Membership characterization for `CovectorComplex.separator`. -/
@[simp, grind =]
theorem mem_separator (X Y : E → SignType) (e : E) :
    e ∈ separator X Y ↔ X e = -Y e ∧ X e ≠ 0 := Iff.rfl

/-- Symmetry of the separator set. -/
theorem separator_comm (X Y : E → SignType) : separator X Y = separator Y X := by
  ext e
  simp only [mem_separator]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by rw [h1, neg_neg], fun hy ↦ h2 (by rw [h1, hy, neg_zero])⟩
  · exact ⟨by rw [h1, neg_neg], fun hx ↦ h2 (by rw [h1, hx, neg_zero])⟩

/-- The separator of a sign vector with itself is empty. -/
@[simp, grind =]
theorem separator_self (X : E → SignType) : separator X X = ∅ := by
  ext e
  simp

/-- The separator with the zero vector on the left is empty. -/
@[simp, grind =]
theorem separator_zero_left (X : E → SignType) : separator 0 X = ∅ := by
  ext e
  simp

/-- The separator with the zero vector on the right is empty. -/
@[simp, grind =]
theorem separator_zero_right (X : E → SignType) : separator X 0 = ∅ := by
  ext e
  simp

/-- Every element of `separator X Y` lies in `support X`. -/
theorem separator_subset_support_left (X Y : E → SignType) : separator X Y ⊆ support X :=
  fun _ h ↦ h.2

/-- Every element of `separator X Y` lies in `support Y`. -/
theorem separator_subset_support_right (X Y : E → SignType) : separator X Y ⊆ support Y :=
  fun _ h hy ↦ h.2 (by rw [h.1, hy, neg_zero])

/-- The all-plus sign vector `(+)^E` sending every coordinate to `1`. -/
@[expose] def allPos (E : Type*) : E → SignType := fun _ ↦ 1

/-- Definitional unfolding of `CovectorComplex.allPos`. -/
theorem allPos_def (E : Type*) : allPos E = fun _ ↦ 1 := rfl

/-- Evaluation of `CovectorComplex.allPos`. -/
@[simp, grind =]
theorem allPos_apply (e : E) : allPos E e = 1 := rfl

/-- The all-minus sign vector `(-)^E` sending every coordinate to `-1`. -/
@[expose] def allNeg (E : Type*) : E → SignType := fun _ ↦ -1

/-- Definitional unfolding of `CovectorComplex.allNeg`. -/
theorem allNeg_def (E : Type*) : allNeg E = fun _ ↦ -1 := rfl

/-- Evaluation of `CovectorComplex.allNeg`. -/
@[simp, grind =]
theorem allNeg_apply (e : E) : allNeg E e = -1 := rfl

/-- Negation sends `allPos E` to `allNeg E`. -/
@[simp, grind =]
theorem neg_allPos (E : Type*) : -allPos E = allNeg E := rfl

/-- Negation sends `allNeg E` to `allPos E`. -/
@[simp, grind =]
theorem neg_allNeg (E : Type*) : -allNeg E = allPos E := rfl

/-- The single-negative sign vector `T^f` equal to `-1` at `f` and `1` elsewhere. -/
@[expose] def singleNeg [DecidableEq E] (f : E) : E → SignType := fun g ↦ if g = f then -1 else 1

/-- Definitional unfolding of `CovectorComplex.singleNeg`. -/
theorem singleNeg_def [DecidableEq E] (f : E) :
    singleNeg f = fun g ↦ if g = f then -1 else 1 := rfl

/-- Evaluation of `CovectorComplex.singleNeg`. -/
@[simp, grind =]
theorem singleNeg_apply [DecidableEq E] (f g : E) :
    singleNeg f g = if g = f then -1 else 1 := rfl

/-- At its distinguished coordinate `f`, `singleNeg f f = -1`. -/
theorem singleNeg_self [DecidableEq E] (f : E) : singleNeg f f = -1 := by
  simp

/-- Off its distinguished coordinate `f`, `singleNeg f g = 1`. -/
theorem singleNeg_of_ne [DecidableEq E] {f g : E} (hgf : g ≠ f) : singleNeg f g = 1 := by
  simp [hgf]

/-- Predicate asserting that a sign vector `X : E → SignType` has **full support** (`∀ e, X e ≠ 0`).
-/
@[expose] def IsFullSupport (X : E → SignType) : Prop := ∀ e, X e ≠ 0

/-- Definitional unfolding of `CovectorComplex.IsFullSupport`. -/
theorem isFullSupport_def (X : E → SignType) : IsFullSupport X = ∀ e, X e ≠ 0 := rfl

/-- Characterization of `CovectorComplex.IsFullSupport`. -/
@[grind =]
theorem isFullSupport_iff (X : E → SignType) : IsFullSupport X ↔ ∀ e, X e ≠ 0 := Iff.rfl

/-- Negation preserves full support. -/
theorem isFullSupport_neg (X : E → SignType) : IsFullSupport (-X) ↔ IsFullSupport X := by
  simp [IsFullSupport]

/-- The all-plus vector `allPos E` has full support. -/
theorem isFullSupport_allPos (E : Type*) : IsFullSupport (allPos E) := by
  intro _
  simp

/-- The all-minus vector `allNeg E` has full support. -/
theorem isFullSupport_allNeg (E : Type*) : IsFullSupport (allNeg E) := by
  intro _
  simp

/-- Every single-negative vector `singleNeg f` has full support. -/
theorem isFullSupport_singleNeg [DecidableEq E] (f : E) : IsFullSupport (singleNeg f) := by
  intro g
  by_cases hgf : g = f <;> simp [hgf]

/-- Composing a full-support sign vector `X` on the left with any `Y` returns `X`. -/
theorem comp_eq_left_of_isFullSupport {X : E → SignType} (hX : IsFullSupport X)
    (Y : E → SignType) : comp X Y = X := by
  ext e
  exact comp_apply_of_ne_zero Y (hX e)

/-- Pointwise product of two full-support sign vectors has full support. -/
theorem IsFullSupport.mul {ε₁ ε₂ : E → SignType} (h₁ : IsFullSupport ε₁)
    (h₂ : IsFullSupport ε₂) : IsFullSupport (fun e ↦ ε₁ e * ε₂ e) :=
  fun e ↦ mul_ne_zero (h₁ e) (h₂ e)

/-- Every coordinate of a full-support sign vector squares to `1`. -/
theorem IsFullSupport.mul_self_apply {ε : E → SignType} (hε : IsFullSupport ε) (e : E) :
    ε e * ε e = 1 := by
  simpa [sq] using SignType.pow_even (ε e) even_two (hε e)

/-- Multiplying twice on the left by a full-support sign vector `ε` recovers the original sign
vector. -/
theorem IsFullSupport.mul_mul_self {ε : E → SignType} (hε : IsFullSupport ε)
    (X : E → SignType) :
    (fun e ↦ ε e * (ε e * X e)) = X := by
  ext e
  rw [← mul_assoc, hε.mul_self_apply e, one_mul]

end SignVectors

/-! ### 2. COM Axioms, Covector Complexes, Topes, Simplicity, Separability, and Reorientation -/

section AxiomsAndStructure

variable {E : Type*}

/-- **Face Symmetry `(FS)`** for a sign-vector family `L : Set (E → SignType)`: for all `X, Y ∈ L`,
the composition `comp X (-Y)` belongs to `L`. -/
@[expose] def HasFaceSymmetry (L : Set (E → SignType)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, comp X (-Y) ∈ L

/-- Definitional unfolding of `CovectorComplex.HasFaceSymmetry`. -/
theorem hasFaceSymmetry_def (L : Set (E → SignType)) :
    HasFaceSymmetry L = ∀ X ∈ L, ∀ Y ∈ L, comp X (-Y) ∈ L := rfl

/-- Characterization of `CovectorComplex.HasFaceSymmetry`. -/
theorem hasFaceSymmetry_iff (L : Set (E → SignType)) :
    HasFaceSymmetry L ↔ ∀ X ∈ L, ∀ Y ∈ L, comp X (-Y) ∈ L := Iff.rfl

/-- **Strong Elimination `(SE)`** for a sign-vector family `L : Set (E → SignType)`: for all
`X, Y ∈ L` and `e ∈ separator X Y`, some `Z ∈ L` vanishes at `e` and agrees with `comp X Y`
outside `separator X Y`. -/
@[expose] def HasStrongElimination (L : Set (E → SignType)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ separator X Y,
    ∃ Z ∈ L, Z e = 0 ∧ ∀ f, f ∉ separator X Y → Z f = comp X Y f

/-- Definitional unfolding of `CovectorComplex.HasStrongElimination`. -/
theorem hasStrongElimination_def (L : Set (E → SignType)) :
    HasStrongElimination L = ∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ separator X Y,
      ∃ Z ∈ L, Z e = 0 ∧ ∀ f, f ∉ separator X Y → Z f = comp X Y f := rfl

/-- Characterization of `CovectorComplex.HasStrongElimination`. -/
theorem hasStrongElimination_iff (L : Set (E → SignType)) :
    HasStrongElimination L ↔ ∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ separator X Y,
      ∃ Z ∈ L, Z e = 0 ∧ ∀ f, f ∉ separator X Y → Z f = comp X Y f := Iff.rfl

/-- **Composition `(C)`** for a sign-vector family `L : Set (E → SignType)`: closure under
`comp`. -/
@[expose] def HasComposition (L : Set (E → SignType)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, comp X Y ∈ L

/-- Definitional unfolding of `CovectorComplex.HasComposition`. -/
theorem hasComposition_def (L : Set (E → SignType)) :
    HasComposition L = ∀ X ∈ L, ∀ Y ∈ L, comp X Y ∈ L := rfl

/-- Characterization of `CovectorComplex.HasComposition`. -/
theorem hasComposition_iff (L : Set (E → SignType)) :
    HasComposition L ↔ ∀ X ∈ L, ∀ Y ∈ L, comp X Y ∈ L := Iff.rfl

/-- Face Symmetry `(FS)` implies Composition `(C)` via `X ∘ Y = X ∘ -(X ∘ -Y)`. -/
theorem hasComposition_of_hasFaceSymmetry {L : Set (E → SignType)} (hFS : HasFaceSymmetry L) :
    HasComposition L := by
  intro X hX Y hY
  rw [← comp_neg_comp_neg X Y]
  exact hFS X hX (comp X (-Y)) (hFS X hX Y hY)

/-- Under Face Symmetry `(FS)`, if `0 ∈ L` then `L` is closed under negation. -/
theorem neg_mem_of_zero_mem {L : Set (E → SignType)} (hFS : HasFaceSymmetry L)
    (h0 : (0 : E → SignType) ∈ L) {X : E → SignType} (hX : X ∈ L) : -X ∈ L := by
  simpa using hFS 0 h0 X hX

end AxiomsAndStructure

end CovectorComplex

/-- A **complex of oriented matroids (covector complex)** on ground type `E` is a family
`covectors : Set (E → SignType)` satisfying Face Symmetry `(FS)` and Strong Elimination `(SE)`. -/
@[ext]
structure CovectorComplex (E : Type*) where
  /-- The underlying set of covectors. -/
  covectors : Set (E → SignType)
  /-- Face Symmetry `(FS)`: closure under `X ∘ (-Y)`. -/
  faceSymmetry : CovectorComplex.HasFaceSymmetry covectors
  /-- Strong Elimination `(SE)` across opposing nonzero coordinates. -/
  strongElimination : CovectorComplex.HasStrongElimination covectors

namespace CovectorComplex

section Core

variable {E : Type*}

/-- Set-membership interface `X ∈ M` meaning `X ∈ M.covectors`. -/
instance instSetLike : SetLike (CovectorComplex E) (E → SignType) where
  coe := CovectorComplex.covectors
  coe_injective _ _ h := CovectorComplex.ext h

/-- Membership in `M.covectors` is equivalent to membership in `M`. -/
@[simp, grind =]
theorem mem_covectors_iff (M : CovectorComplex E) (X : E → SignType) :
    X ∈ M.covectors ↔ X ∈ M := Iff.rfl

/-- Definitional unfolding of the set coercion of a `CovectorComplex`. -/
theorem coe_def (M : CovectorComplex E) : (M : Set (E → SignType)) = M.covectors := rfl

/-- Every covector complex satisfies Composition `(C)`. -/
theorem composition (M : CovectorComplex E) : HasComposition M.covectors :=
  hasComposition_of_hasFaceSymmetry M.faceSymmetry

/-- Covector complexes are closed under composition `comp`. -/
theorem comp_mem (M : CovectorComplex E) {X Y : E → SignType} (hX : X ∈ M) (hY : Y ∈ M) :
    comp X Y ∈ M :=
  M.composition X hX Y hY

/-- Covector complexes are closed under `comp X (-Y)`. -/
theorem neg_comp_mem (M : CovectorComplex E) {X Y : E → SignType} (hX : X ∈ M) (hY : Y ∈ M) :
    comp X (-Y) ∈ M :=
  M.faceSymmetry X hX Y hY

/-- The set of **topes** of `M`: covectors in `M` with full support. -/
@[expose] def topes (M : CovectorComplex E) : Set (E → SignType) :=
  {X ∈ M.covectors | IsFullSupport X}

/-- Definitional unfolding of `CovectorComplex.topes`. -/
theorem topes_def (M : CovectorComplex E) :
    M.topes = {X ∈ M.covectors | IsFullSupport X} := rfl

/-- Membership characterization for `CovectorComplex.topes`. -/
@[simp, grind =]
theorem mem_topes_iff (M : CovectorComplex E) (X : E → SignType) :
    X ∈ M.topes ↔ X ∈ M ∧ IsFullSupport X := Iff.rfl

/-- A covector complex `M` is an **oriented matroid** if the zero sign vector belongs to `M`. -/
@[expose] def IsOrientedMatroid (M : CovectorComplex E) : Prop :=
  (0 : E → SignType) ∈ M.covectors

/-- Definitional unfolding of `CovectorComplex.IsOrientedMatroid`. -/
theorem isOrientedMatroid_def (M : CovectorComplex E) :
    M.IsOrientedMatroid = ((0 : E → SignType) ∈ M.covectors) := rfl

/-- Characterization of `CovectorComplex.IsOrientedMatroid`. -/
theorem isOrientedMatroid_iff (M : CovectorComplex E) :
    M.IsOrientedMatroid ↔ (0 : E → SignType) ∈ M := Iff.rfl

/-- In an oriented matroid, `0` is a covector. -/
theorem IsOrientedMatroid.zero_mem {M : CovectorComplex E} (hM : M.IsOrientedMatroid) :
    (0 : E → SignType) ∈ M := hM

/-- Oriented matroids are closed under sign negation. -/
theorem IsOrientedMatroid.neg_mem {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    {X : E → SignType} (hX : X ∈ M) : -X ∈ M :=
  neg_mem_of_zero_mem M.faceSymmetry hM hX

/-- A covector complex `M` is **simple** if every coordinate realizes all three signs `{0, 1, -1}`
and every pair of distinct coordinates realizes all three product signs `{0, 1, -1}`. -/
@[expose] def IsSimple (M : CovectorComplex E) : Prop :=
  (∀ e : E, ∀ s : SignType, ∃ X ∈ M.covectors, X e = s) ∧
    (∀ e f : E, e ≠ f → ∀ s : SignType, ∃ X ∈ M.covectors, X e * X f = s)

/-- Definitional unfolding of `CovectorComplex.IsSimple`. -/
theorem isSimple_def (M : CovectorComplex E) :
    M.IsSimple =
      ((∀ e : E, ∀ s : SignType, ∃ X ∈ M.covectors, X e = s) ∧
        (∀ e f : E, e ≠ f → ∀ s : SignType, ∃ X ∈ M.covectors, X e * X f = s)) := rfl

/-- Characterization of `CovectorComplex.IsSimple`. -/
theorem isSimple_iff (M : CovectorComplex E) :
    M.IsSimple ↔
      (∀ e : E, ∀ s : SignType, ∃ X ∈ M, X e = s) ∧
        (∀ e f : E, e ≠ f → ∀ s : SignType, ∃ X ∈ M, X e * X f = s) := Iff.rfl

/-- Set-image formulation of `CovectorComplex.IsSimple`: coordinate projections and pairwise
sign-product projections surject onto `Set.univ`. -/
theorem isSimple_iff_image (M : CovectorComplex E) :
    M.IsSimple ↔
      (∀ e : E, (fun X : E → SignType ↦ X e) '' M.covectors = Set.univ) ∧
        (∀ e f : E, e ≠ f → (fun X : E → SignType ↦ X e * X f) '' M.covectors = Set.univ) := by
  simp [IsSimple, Set.eq_univ_iff_forall]

/-- A pair `(V, W)` of subsets of `E` is **separable** in `M` if some covector of `M` equals `1`
on `V` and `-1` on `W`. -/
@[expose] def IsSeparable (M : CovectorComplex E) (V W : Set E) : Prop :=
  ∃ X ∈ M.covectors, (∀ v ∈ V, X v = 1) ∧ (∀ w ∈ W, X w = -1)

/-- Definitional unfolding of `CovectorComplex.IsSeparable`. -/
theorem isSeparable_def (M : CovectorComplex E) (V W : Set E) :
    M.IsSeparable V W =
      ∃ X ∈ M.covectors, (∀ v ∈ V, X v = 1) ∧ (∀ w ∈ W, X w = -1) := rfl

/-- Characterization of `CovectorComplex.IsSeparable`. -/
theorem isSeparable_iff (M : CovectorComplex E) (V W : Set E) :
    M.IsSeparable V W ↔ ∃ X ∈ M, (∀ v ∈ V, X v = 1) ∧ (∀ w ∈ W, X w = -1) := Iff.rfl

/-- Separability of `(Set.univ, ∅)` is equivalent to `allPos E ∈ M.topes`. -/
theorem isSeparable_univ_empty_iff (M : CovectorComplex E) :
    M.IsSeparable Set.univ ∅ ↔ allPos E ∈ M.topes := by
  rw [isSeparable_iff, mem_topes_iff]
  constructor
  · rintro ⟨X, hX, hpos, -⟩
    have hX_eq : X = allPos E := funext fun e ↦ hpos e trivial
    exact ⟨hX_eq ▸ hX, isFullSupport_allPos E⟩
  · rintro ⟨hmem, -⟩
    exact ⟨allPos E, hmem, fun _ _ ↦ rfl, fun _ hw ↦ False.elim hw⟩

/-- Face Symmetry `(FS)` is preserved under coordinatewise multiplication by any `ε`. -/
theorem hasFaceSymmetry_reorient {L : Set (E → SignType)} (hFS : HasFaceSymmetry L)
    (ε : E → SignType) :
    HasFaceSymmetry {X | (fun e ↦ ε e * X e) ∈ L} := by
  intro X hX Y hY
  have hcomp : (fun e ↦ ε e * comp X (-Y) e) =
      comp (fun e ↦ ε e * X e) (-(fun e ↦ ε e * Y e)) := by
    ext e
    by_cases hε : ε e = 0 <;> by_cases hX0 : X e = 0 <;> simp [hε, hX0, mul_neg]
  change (fun e ↦ ε e * comp X (-Y) e) ∈ L
  rw [hcomp]
  exact hFS (fun e ↦ ε e * X e) hX (fun e ↦ ε e * Y e) hY

/-- Strong Elimination `(SE)` is preserved under reorientation by a full-support sign vector. -/
theorem hasStrongElimination_reorient {L : Set (E → SignType)} (hSE : HasStrongElimination L)
    {ε : E → SignType} (hε : IsFullSupport ε) :
    HasStrongElimination {X | (fun e ↦ ε e * X e) ∈ L} := by
  intro X hX Y hY e he
  let X' : E → SignType := fun i ↦ ε i * X i
  let Y' : E → SignType := fun i ↦ ε i * Y i
  have he' : e ∈ separator X' Y' := by
    refine ⟨?_, mul_ne_zero (hε e) he.2⟩
    simpa [X', Y', mul_neg] using congrArg (ε e * ·) he.1
  obtain ⟨Z', hZ', hZ'e, hZ'out⟩ := hSE X' hX Y' hY e he'
  refine ⟨fun i ↦ ε i * Z' i, ?_, ?_, fun f hf ↦ ?_⟩
  · change (fun i ↦ ε i * (ε i * Z' i)) ∈ L
    rwa [hε.mul_mul_self Z']
  · simp [hZ'e]
  · have hf' : f ∉ separator X' Y' := fun hf_in ↦ hf <| by
      have hsq : ε f * ε f = 1 := hε.mul_self_apply f
      refine ⟨?_, fun hXf ↦ hf_in.2 (by simp [X', hXf])⟩
      have hmul := congrArg (ε f * ·) hf_in.1
      simpa [X', Y', mul_neg, ← mul_assoc, hsq] using hmul
    have hcomp_f : comp X' Y' f = ε f * comp X Y f := by
      by_cases hXf : X f = 0 <;> simp [X', Y', hXf, hε f]
    dsimp only
    rw [hZ'out f hf', hcomp_f, ← mul_assoc, hε.mul_self_apply f, one_mul]

/-- **Reorientation** of a covector complex `M` by a full-support sign assignment `ε : E → SignType`
(`hε : IsFullSupport ε`), negating coordinates where `ε e = -1`. -/
@[expose] def reorient (M : CovectorComplex E) (ε : E → SignType) (hε : IsFullSupport ε) :
    CovectorComplex E where
  covectors := {X | (fun e ↦ ε e * X e) ∈ M.covectors}
  faceSymmetry := hasFaceSymmetry_reorient M.faceSymmetry ε
  strongElimination := hasStrongElimination_reorient M.strongElimination hε

/-- Definitional unfolding of `CovectorComplex.reorient`. -/
theorem reorient_def (M : CovectorComplex E) (ε : E → SignType) (hε : IsFullSupport ε) :
    (M.reorient ε hε).covectors = {X | (fun e ↦ ε e * X e) ∈ M.covectors} := rfl

/-- Membership characterization for `CovectorComplex.reorient`. -/
@[simp, grind =]
theorem mem_reorient_iff (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε)
    (X : E → SignType) :
    X ∈ M.reorient ε hε ↔ (fun e ↦ ε e * X e) ∈ M := Iff.rfl

/-- Reorientation by the same full-support sign vector `ε` is an involution. -/
@[simp, grind =]
theorem reorient_reorient (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε) :
    (M.reorient ε hε).reorient ε hε = M := by
  ext X
  simp only [mem_covectors_iff, mem_reorient_iff]
  rw [hε.mul_mul_self X]

/-- Sequential reorientations compose by pointwise multiplication of the sign vectors. -/
theorem reorient_reorient_mul (M : CovectorComplex E) {ε₁ ε₂ : E → SignType}
    (h₁ : IsFullSupport ε₁) (h₂ : IsFullSupport ε₂) :
    (M.reorient ε₁ h₁).reorient ε₂ h₂ =
      M.reorient (fun e ↦ ε₁ e * ε₂ e) (h₁.mul h₂) := by
  ext X
  simp [mul_assoc]

/-- Reorientation by `allPos E` acts as the identity. -/
@[simp]
theorem reorient_allPos (M : CovectorComplex E) :
    M.reorient (allPos E) (isFullSupport_allPos E) = M := by
  ext X
  simp

/-- Image characterization of the covectors of `M.reorient ε hε`. -/
theorem covectors_reorient_eq_image (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) :
    (M.reorient ε hε).covectors = (fun X e ↦ ε e * X e) '' M.covectors := by
  ext X
  simp only [reorient_def, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hX
    exact ⟨fun e ↦ ε e * X e, hX, hε.mul_mul_self X⟩
  · rintro ⟨Y, hY, rfl⟩
    simpa [hε.mul_mul_self Y] using hY

/-- Topes of a reoriented complex are the reoriented topes of the original complex. -/
theorem mem_topes_reorient_iff (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε)
    (X : E → SignType) :
    X ∈ (M.reorient ε hε).topes ↔ (fun e ↦ ε e * X e) ∈ M.topes := by
  simp only [mem_topes_iff, mem_reorient_iff, isFullSupport_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e ↦ mul_ne_zero (hε e) (h e), fun h e hXe ↦ ?_⟩
  exact h e (by simp [hXe])

/-- Set-level characterization of topes under reorientation. -/
@[simp, grind =]
theorem topes_reorient (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε) :
    (M.reorient ε hε).topes = {X | (fun e ↦ ε e * X e) ∈ M.topes} := by
  ext X
  exact mem_topes_reorient_iff M hε X

/-- Reorientation preserves the oriented matroid property (`0 ∈ covectors`). -/
@[simp, grind =]
theorem isOrientedMatroid_reorient_iff (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) :
    (M.reorient ε hε).IsOrientedMatroid ↔ M.IsOrientedMatroid := by
  rw [isOrientedMatroid_iff, mem_reorient_iff]
  simp only [Pi.zero_apply, mul_zero]
  rfl

/-- Reorientation preserves simplicity. -/
@[simp, grind =]
theorem isSimple_reorient_iff (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) :
    (M.reorient ε hε).IsSimple ↔ M.IsSimple := by
  have hsingle (N : CovectorComplex E) (δ : E → SignType) (hδ : IsFullSupport δ) :
      (∀ e : E, ∀ s : SignType, ∃ X ∈ N.reorient δ hδ, X e = s) →
        (∀ e : E, ∀ s : SignType, ∃ X ∈ N, X e = s) := by
    intro h e s
    obtain ⟨X, hX, hXe⟩ := h e (δ e * s)
    refine ⟨fun i ↦ δ i * X i, hX, ?_⟩
    dsimp only
    rw [hXe, ← mul_assoc, hδ.mul_self_apply e, one_mul]
  have hpair (N : CovectorComplex E) (δ : E → SignType) (hδ : IsFullSupport δ) :
      (∀ e f : E, e ≠ f → ∀ s : SignType, ∃ X ∈ N.reorient δ hδ, X e * X f = s) →
        (∀ e f : E, e ≠ f → ∀ s : SignType, ∃ X ∈ N, X e * X f = s) := by
    intro h e f hef s
    obtain ⟨X, hX, hXef⟩ := h e f hef (δ e * δ f * s)
    refine ⟨fun i ↦ δ i * X i, hX, ?_⟩
    calc
      (δ e * X e) * (δ f * X f) = (δ e * δ f) * (X e * X f) := by
        rw [mul_assoc, mul_left_comm (X e) (δ f) (X f), ← mul_assoc]
      _ = (δ e * δ f) * (δ e * δ f * s) := by rw [hXef]
      _ = (δ e * δ e) * (δ f * δ f) * s := by
        rw [← mul_assoc (δ e * δ f), mul_assoc (δ e) (δ f) (δ e * δ f),
          mul_left_comm (δ f) (δ e) (δ f), ← mul_assoc (δ e)]
      _ = s := by rw [hδ.mul_self_apply e, hδ.mul_self_apply f, one_mul, one_mul]
  refine ⟨fun ⟨hs, hp⟩ ↦ ⟨hsingle M ε hε hs, hpair M ε hε hp⟩, fun ⟨hs, hp⟩ ↦ ⟨?_, ?_⟩⟩
  · exact hsingle (M.reorient ε hε) ε hε (by simpa [reorient_reorient] using hs)
  · exact hpair (M.reorient ε hε) ε hε (by simpa [reorient_reorient] using hp)

/-- Separability transport under reorientation by `ε`. -/
theorem isSeparable_reorient_iff (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) (V W : Set E) :
    (M.reorient ε hε).IsSeparable V W ↔
      M.IsSeparable
        ((V ∩ {e | ε e = 1}) ∪ (W ∩ {e | ε e = -1}))
        ((W ∩ {e | ε e = 1}) ∪ (V ∩ {e | ε e = -1})) := by
  simp only [isSeparable_iff, mem_reorient_iff]
  constructor
  · rintro ⟨X, hX, hV, hW⟩
    refine ⟨fun e ↦ ε e * X e, hX, ?_, ?_⟩
    · rintro e (⟨heV, he1⟩ | ⟨heW, heneg⟩) <;> dsimp only
      · rw [show ε e = 1 from he1, one_mul, hV e heV]
      · rw [show ε e = -1 from heneg, hW e heW]; rfl
    · rintro e (⟨heW, he1⟩ | ⟨heV, heneg⟩) <;> dsimp only
      · rw [show ε e = 1 from he1, one_mul, hW e heW]
      · rw [show ε e = -1 from heneg, hV e heV]; rfl
  · rintro ⟨Y, hY, hV', hW'⟩
    refine ⟨fun e ↦ ε e * Y e, ?_, ?_, ?_⟩
    · simpa [hε.mul_mul_self Y] using hY
    · intro v hv
      dsimp only
      rcases SignType.trichotomy (ε v) with h | h | h
      · rw [h, hW' v (Or.inr ⟨hv, h⟩)]; rfl
      · exact False.elim (hε v h)
      · rw [h, one_mul, hV' v (Or.inl ⟨hv, h⟩)]
    · intro w hw
      dsimp only
      rcases SignType.trichotomy (ε w) with h | h | h
      · rw [h, hV' w (Or.inr ⟨hw, h⟩)]; rfl
      · exact False.elim (hε w h)
      · rw [h, one_mul, hW' w (Or.inl ⟨hw, h⟩)]

/-- Reorientation that fixes signs on `V ∪ W` preserves separability of `(V, W)`. -/
theorem isSeparable_reorient_of_eq_one (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) {V W : Set E} (hfix : ∀ e ∈ V ∪ W, ε e = 1) :
    (M.reorient ε hε).IsSeparable V W ↔ M.IsSeparable V W := by
  rw [isSeparable_reorient_iff]
  have hV1 : (V ∩ {e | ε e = 1}) ∪ (W ∩ {e | ε e = -1}) = V := by
    ext e
    constructor
    · rintro (⟨hv, -⟩ | ⟨hw, hneg⟩)
      · exact hv
      · have h1 := hfix e (Or.inr hw)
        have hneg' : ε e = -1 := hneg
        rw [h1] at hneg'
        cases hneg'
    · intro hv
      exact Or.inl ⟨hv, hfix e (Or.inl hv)⟩
  have hW1 : (W ∩ {e | ε e = 1}) ∪ (V ∩ {e | ε e = -1}) = W := by
    ext e
    constructor
    · rintro (⟨hw, -⟩ | ⟨hv, hneg⟩)
      · exact hw
      · have h1 := hfix e (Or.inl hv)
        have hneg' : ε e = -1 := hneg
        rw [h1] at hneg'
        cases hneg'
    · intro hw
      exact Or.inl ⟨hw, hfix e (Or.inr hw)⟩
  rw [hV1, hW1]

/-- Separability of a partition `(V, W)` of `E` is equivalent to `allPos E` being a tope of the
complex obtained by negating `W`. -/
theorem isSeparable_iff_allPos_mem_topes_reorient (M : CovectorComplex E) {V W : Set E}
    (hdisj : Disjoint V W) (hcov : V ∪ W = Set.univ) :
    let ε : E → SignType := by classical exact fun e ↦ if e ∈ W then -1 else 1
    M.IsSeparable V W ↔
      allPos E ∈ (M.reorient ε (fun e ↦ by
        classical
        by_cases hw : e ∈ W <;> simp [ε, hw])).topes := by
  classical
  let ε : E → SignType := fun e ↦ if e ∈ W then -1 else 1
  have hε : IsFullSupport ε := fun e ↦ by by_cases hw : e ∈ W <;> simp [ε, hw]
  dsimp only
  rw [← isSeparable_univ_empty_iff, isSeparable_reorient_iff M hε Set.univ ∅]
  have hL : (Set.univ ∩ {e | ε e = 1}) ∪ (∅ ∩ {e | ε e = -1}) = V := by
    ext e
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and,
      Set.empty_inter, Set.mem_empty_iff_false, or_false]
    dsimp only [ε]
    constructor
    · intro h
      have heW : e ∉ W := fun hw ↦ by simp [hw] at h
      have heVW : e ∈ V ∪ W := hcov ▸ Set.mem_univ e
      exact heVW.resolve_right heW
    · intro hv
      have heW : e ∉ W := Set.disjoint_left.mp hdisj hv
      simp [heW]
  have hR : (∅ ∩ {e | ε e = 1}) ∪ (Set.univ ∩ {e | ε e = -1}) = W := by
    ext e
    simp only [Set.empty_inter, Set.mem_union, Set.mem_empty_iff_false, Set.mem_inter_iff,
      Set.mem_univ, Set.mem_ofPred_eq, true_and, false_or]
    dsimp only [ε]
    by_cases hw : e ∈ W <;> simp [hw]
  rw [hL, hR]

end Core

/-! ### 3. Canonical Complexes and Axiom-Separation Witnesses -/

section CanonicalWitnesses

variable {E : Type*}

/-- The **full cube covector complex** `univComplex E`, containing every sign vector
`E → SignType`. -/
@[expose] def univComplex (E : Type*) : CovectorComplex E where
  covectors := Set.univ
  faceSymmetry _ _ _ _ := trivial
  strongElimination X _ Y _ e he := by
    classical
    refine ⟨fun f ↦ if f = e then 0 else comp X Y f, trivial, by simp, fun f hf ↦ ?_⟩
    have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
    simp [hfe]

/-- Every sign vector belongs to `univComplex E`. -/
@[simp]
theorem mem_univComplex (X : E → SignType) : X ∈ univComplex E := trivial

/-- The full cube complex is an oriented matroid. -/
theorem isOrientedMatroid_univComplex (E : Type*) : (univComplex E).IsOrientedMatroid :=
  trivial

/-- The full cube complex is simple for every ground type `E`. -/
theorem isSimple_univComplex (E : Type*) : (univComplex E).IsSimple := by
  classical
  refine ⟨fun e s ↦ ⟨fun _ ↦ s, trivial, rfl⟩, fun e f hef s ↦ ?_⟩
  refine ⟨fun g ↦ if g = e then s else 1, trivial, ?_⟩
  simp [hef.symm]

/-- The **empty covector complex** `emptyComplex E` with `covectors = ∅`. -/
@[expose] def emptyComplex (E : Type*) : CovectorComplex E where
  covectors := ∅
  faceSymmetry _ hX := False.elim hX
  strongElimination _ hX := False.elim hX

/-- Membership characterization for `CovectorComplex.emptyComplex`. -/
@[simp, grind =]
theorem mem_emptyComplex_iff (X : E → SignType) : X ∈ emptyComplex E ↔ False :=
  Iff.rfl

/-- No sign vector belongs to `emptyComplex E`. -/
theorem notMem_emptyComplex (X : E → SignType) : X ∉ emptyComplex E :=
  id

/-- The empty covector complex is simple if and only if the ground type `E` is empty. -/
theorem isSimple_emptyComplex_iff (E : Type*) :
    (emptyComplex E).IsSimple ↔ IsEmpty E := by
  constructor
  · rintro ⟨hs, -⟩
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨_, hX, -⟩ := hs e 0
    exact hX
  · intro hE
    exact ⟨fun e ↦ hE.elim e, fun e ↦ hE.elim e⟩

/-- The **negative-halfspace complex** `minusComplex E`, consisting of all sign vectors having at
least one `-1` coordinate. -/
@[expose] def minusComplex (E : Type*) : CovectorComplex E where
  covectors := {X : E → SignType | ∃ i, X i = -1}
  faceSymmetry := fun X ⟨i, hi⟩ Y _ ↦
    ⟨i, by rw [comp_apply_of_ne_zero (-Y) (by simp [hi]), hi]⟩
  strongElimination := fun X ⟨i, hi⟩ Y ⟨j, hj⟩ e he ↦ by
    classical
    by_cases hiS : i ∈ separator X Y
    · by_cases hie : i = e
      · subst hie
        have hje : j ≠ i := by
          rintro rfl
          have h1 := he.1
          rw [hi, hj] at h1
          cases h1
        by_cases hjS : j ∈ separator X Y
        · refine ⟨fun f ↦ if f = i then 0 else if f = j then -1 else comp X Y f,
            ⟨j, by simp [hje]⟩, by simp, fun f hf ↦ ?_⟩
          have hfe : f ≠ i := fun h ↦ hf (h ▸ he)
          have hfj : f ≠ j := fun h ↦ hf (h ▸ hjS)
          simp [hfe, hfj]
        · have hcompj : comp X Y j = -1 := by
            by_cases hXj : X j = 0
            · rw [comp_apply_of_zero Y hXj, hj]
            · have hne : X j ≠ 1 := fun h1 ↦ hjS ⟨by simp [h1, hj], hXj⟩
              rcases SignType.trichotomy (X j) with hneg | h0 | hpos
              · rw [comp_apply_of_ne_zero Y hXj, hneg]
              · exact False.elim (hXj h0)
              · exact False.elim (hne hpos)
          refine ⟨fun f ↦ if f = i then 0 else comp X Y f,
            ⟨j, by dsimp only; split_ifs with h <;> [exact absurd h hje; exact hcompj]⟩, by simp,
            fun f hf ↦ by simp [show f ≠ i from fun h ↦ hf (h ▸ he)]⟩
      · refine ⟨fun f ↦ if f = e then 0 else if f = i then -1 else comp X Y f,
          ⟨i, by simp [hie]⟩, by simp, fun f hf ↦ ?_⟩
        have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
        have hfi : f ≠ i := fun h ↦ hf (h ▸ hiS)
        simp [hfe, hfi]
    · have hie : i ≠ e := fun h ↦ hiS (h ▸ he)
      refine ⟨fun f ↦ if f = e then 0 else comp X Y f,
        ⟨i, by
          dsimp only; split_ifs with h
          · exact absurd h hie
          · rw [comp_apply_of_ne_zero Y (by simp [hi]), hi]⟩,
        by simp, fun f hf ↦ by simp [show f ≠ e from fun h ↦ hf (h ▸ he)]⟩

/-- Membership characterization for `CovectorComplex.minusComplex`. -/
@[grind =]
theorem mem_minusComplex_iff (X : E → SignType) :
    X ∈ minusComplex E ↔ ∃ i : E, X i = -1 := Iff.rfl

/-- `minusComplex E` is not an oriented matroid because `0` has no `-1` coordinate. -/
theorem not_isOrientedMatroid_minusComplex (E : Type*) :
    ¬ (minusComplex E).IsOrientedMatroid := by
  rintro ⟨i, hi⟩
  simp at hi

/-- The all-plus vector does not belong to `minusComplex E`. -/
theorem allPos_notMem_minusComplex (E : Type*) : allPos E ∉ minusComplex E := by
  rintro ⟨i, hi⟩
  simp at hi

/-- Every single-negative vector `singleNeg f` is a tope of `minusComplex E`. -/
theorem singleNeg_mem_topes_minusComplex [DecidableEq E] (f : E) :
    singleNeg f ∈ (minusComplex E).topes :=
  ⟨⟨f, singleNeg_self f⟩, isFullSupport_singleNeg f⟩

/-- On any nontrivial ground type `E`, `minusComplex E` is simple. -/
theorem isSimple_minusComplex [Nontrivial E] : (minusComplex E).IsSimple := by
  classical
  refine ⟨fun e s ↦ ?_, fun e f hef s ↦ ?_⟩
  · obtain ⟨j, hje⟩ := exists_ne e
    refine ⟨fun g ↦ if g = e then s else if g = j then -1 else 0,
      ⟨j, by simp [hje]⟩, by simp⟩
  · refine ⟨fun g ↦ if g = e then (if s = 0 then 0 else -s) else if g = f then -1 else 0,
      ⟨f, by simp [hef.symm]⟩, ?_⟩
    simp only [ite_true, hef.symm, ite_false]
    rcases SignType.trichotomy s with rfl | rfl | rfl <;> decide

/-- `minusComplex E` is simple if and only if `E` is empty or nontrivial (`|E| ≠ 1`). -/
theorem isSimple_minusComplex_iff (E : Type*) :
    (minusComplex E).IsSimple ↔ IsEmpty E ∨ Nontrivial E := by
  constructor
  · intro h
    by_cases hne : Nonempty E
    · right
      obtain ⟨e₀⟩ := hne
      obtain ⟨X, ⟨j, hj⟩, hX0⟩ := h.1 e₀ 0
      have hjne : j ≠ e₀ := fun heq ↦ by
        rw [heq, hX0] at hj
        cases hj
      exact ⟨⟨j, e₀, hjne⟩⟩
    · left
      exact not_nonempty_iff.mp hne
  · rintro (hE | hE)
    · exact ⟨fun e ↦ hE.elim e, fun e ↦ hE.elim e⟩
    · exact isSimple_minusComplex

/-- The **directed-circuit oriented matroid** `directedCircuit E`, consisting of `0` together with
all sign vectors taking both values `1` and `-1`. -/
@[expose] def directedCircuit (E : Type*) : CovectorComplex E where
  covectors := {0} ∪ {X : E → SignType | (∃ i, X i = 1) ∧ (∃ j, X j = -1)}
  faceSymmetry := by
    rintro X (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩) Y hY
    · rcases hY with rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨⟨j, by simp [hj]⟩, ⟨i, by simp [hi]⟩⟩
    · exact Or.inr
        ⟨⟨i, by rw [comp_apply_of_ne_zero (-Y) (by simp [hi]), hi]⟩,
          ⟨j, by rw [comp_apply_of_ne_zero (-Y) (by simp [hj]), hj]⟩⟩
  strongElimination := by
    classical
    rintro X (rfl | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩) Y (rfl | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩) e he
    · exact False.elim (by simp at he)
    · exact False.elim (by simp at he)
    · exact False.elim (by simp at he)
    · by_cases hp : ∃ f, f ∉ separator X Y ∧ comp X Y f = 1
      · by_cases hq : ∃ f, f ∉ separator X Y ∧ comp X Y f = -1
        · obtain ⟨fp, hfpS, hfp1⟩ := hp
          obtain ⟨fq, hfqS, hfqn⟩ := hq
          have hfp_ne : fp ≠ e := fun h ↦ hfpS (h ▸ he)
          have hfq_ne : fq ≠ e := fun h ↦ hfqS (h ▸ he)
          refine ⟨fun f ↦ if f = e then 0 else comp X Y f,
            Or.inr
              ⟨⟨fp, by dsimp only; split_ifs with h <;> [exact absurd h hfp_ne; exact hfp1]⟩,
               ⟨fq, by dsimp only; split_ifs with h <;> [exact absurd h hfq_ne; exact hfqn]⟩⟩,
            by simp, fun f hf ↦ by simp [show f ≠ e from fun h ↦ hf (h ▸ he)]⟩
        · have hex : ∃ k ∈ separator X Y, k ≠ e := by
            by_contra! honly
            apply hq
            rcases SignType.trichotomy (X e) with hXe | hXe | hXe
            · have hYe : Y e = 1 := by
                have := he.1; rw [hXe] at this; exact neg_eq_iff_eq_neg.mp this.symm
              have hj₂_ne : j₂ ≠ e := by intro h; rw [h, hYe] at hj₂; cases hj₂
              have hj₂S : j₂ ∉ separator X Y := fun h ↦ hj₂_ne (honly j₂ h)
              refine ⟨j₂, hj₂S, ?_⟩
              by_cases hXj : X j₂ = 0
              · rw [comp_apply_of_zero Y hXj, hj₂]
              · have hne1 : X j₂ ≠ 1 := fun h1 ↦ hj₂S ⟨by simp [h1, hj₂], hXj⟩
                rcases SignType.trichotomy (X j₂) with hn | h0 | hp1
                · rw [comp_apply_of_ne_zero Y hXj, hn]
                · exact False.elim (hXj h0)
                · exact False.elim (hne1 hp1)
            · exact False.elim (he.2 hXe)
            · have hj₁_ne : j₁ ≠ e := by intro h; rw [h, hXe] at hj₁; cases hj₁
              exact ⟨j₁, fun h ↦ hj₁_ne (honly j₁ h),
                by rw [comp_apply_of_ne_zero Y (by simp [hj₁]), hj₁]⟩
          obtain ⟨fp, hfpS, hfp1⟩ := hp
          obtain ⟨k, hkS, hke⟩ := hex
          refine ⟨fun f ↦ if f = k then -1 else if f ∈ separator X Y then 0 else comp X Y f,
            Or.inr ⟨⟨fp, ?_⟩, ⟨k, by simp⟩⟩, by simp [hke.symm, he], fun f hf ↦ ?_⟩
          · have hfpk : fp ≠ k := fun h ↦ hfpS (h ▸ hkS)
            dsimp only
            by_cases h1 : fp = k
            · exact absurd h1 hfpk
            · simp only [h1, ↓reduceIte, hfpS]
              exact hfp1
          · have hfk : f ≠ k := fun h ↦ hf (h ▸ hkS)
            simp [hfk, hf]
      · by_cases hq : ∃ f, f ∉ separator X Y ∧ comp X Y f = -1
        · have hex : ∃ k ∈ separator X Y, k ≠ e := by
            by_contra! honly
            apply hp
            rcases SignType.trichotomy (X e) with hXe | hXe | hXe
            · have hi₁_ne : i₁ ≠ e := by intro h; rw [h, hXe] at hi₁; cases hi₁
              exact ⟨i₁, fun h ↦ hi₁_ne (honly i₁ h),
                by rw [comp_apply_of_ne_zero Y (by simp [hi₁]), hi₁]⟩
            · exact False.elim (he.2 hXe)
            · have hYe : Y e = -1 := by
                have := he.1; rw [hXe] at this; exact neg_eq_iff_eq_neg.mp this.symm
              have hi₂_ne : i₂ ≠ e := by intro h; rw [h, hYe] at hi₂; cases hi₂
              have hi₂S : i₂ ∉ separator X Y := fun h ↦ hi₂_ne (honly i₂ h)
              refine ⟨i₂, hi₂S, ?_⟩
              by_cases hXi : X i₂ = 0
              · rw [comp_apply_of_zero Y hXi, hi₂]
              · have hnen : X i₂ ≠ -1 := fun hn ↦ hi₂S ⟨by simp [hn, hi₂], hXi⟩
                rcases SignType.trichotomy (X i₂) with hn | h0 | hp1
                · exact False.elim (hnen hn)
                · exact False.elim (hXi h0)
                · rw [comp_apply_of_ne_zero Y hXi, hp1]
          obtain ⟨fq, hfqS, hfqn⟩ := hq
          obtain ⟨k, hkS, hke⟩ := hex
          refine ⟨fun f ↦ if f = k then 1 else if f ∈ separator X Y then 0 else comp X Y f,
            Or.inr ⟨⟨k, by simp⟩, ⟨fq, ?_⟩⟩, by simp [hke.symm, he], fun f hf ↦ ?_⟩
          · have hfqk : fq ≠ k := fun h ↦ hfqS (h ▸ hkS)
            dsimp only
            by_cases h1 : fq = k
            · exact absurd h1 hfqk
            · simp only [h1, ↓reduceIte, hfqS]
              exact hfqn
          · have hfk : f ≠ k := fun h ↦ hf (h ▸ hkS)
            simp [hfk, hf]
        · refine ⟨0, Or.inl rfl, rfl, fun f hf ↦ ?_⟩
          rcases SignType.trichotomy (comp X Y f) with hc | hc | hc
          · exact False.elim (hq ⟨f, hf, hc⟩)
          · exact hc.symm
          · exact False.elim (hp ⟨f, hf, hc⟩)

/-- Membership characterization for `CovectorComplex.directedCircuit`. -/
@[grind =]
theorem mem_directedCircuit_iff (X : E → SignType) :
    X ∈ directedCircuit E ↔ X = 0 ∨ (∃ i : E, X i = 1) ∧ (∃ j : E, X j = -1) :=
  Iff.rfl

/-- `directedCircuit E` is an oriented matroid. -/
theorem isOrientedMatroid_directedCircuit (E : Type*) :
    (directedCircuit E).IsOrientedMatroid :=
  Or.inl rfl

/-- On any nonempty ground type `E`, the all-plus vector does not belong to `directedCircuit E`. -/
theorem allPos_notMem_directedCircuit (E : Type*) [Nonempty E] :
    allPos E ∉ directedCircuit E := by
  rintro (h0 | ⟨-, ⟨j, hj⟩⟩)
  · obtain ⟨e⟩ := ‹Nonempty E›
    have h := congr_fun h0 e
    simp at h
  · simp at hj

/-- On any nontrivial ground type `E`, every single-negative vector `singleNeg f` is a tope of
`directedCircuit E`. -/
theorem singleNeg_mem_topes_directedCircuit [Nontrivial E] [DecidableEq E] (f : E) :
    singleNeg f ∈ (directedCircuit E).topes := by
  obtain ⟨g, hgf⟩ := exists_ne f
  exact ⟨Or.inr ⟨⟨g, singleNeg_of_ne hgf⟩, ⟨f, singleNeg_self f⟩⟩, isFullSupport_singleNeg f⟩

/-- Whenever `E` has at least three distinct elements, `directedCircuit E` is simple. -/
theorem isSimple_directedCircuit (h3 : ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (directedCircuit E).IsSimple := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  refine ⟨fun e s ↦ ?_, fun e f hef s ↦ ?_⟩
  · rcases SignType.trichotomy s with rfl | rfl | rfl
    · have hj : ∃ j : E, j ≠ e := by
        by_cases h : e = a
        · subst h; exact ⟨b, hab.symm⟩
        · exact ⟨a, Ne.symm h⟩
      obtain ⟨j, hje⟩ := hj
      exact ⟨fun g ↦ if g = e then -1 else if g = j then 1 else 0,
        Or.inr ⟨⟨j, by simp [hje]⟩, ⟨e, by simp⟩⟩, by simp⟩
    · exact ⟨0, Or.inl rfl, rfl⟩
    · have hj : ∃ j : E, j ≠ e := by
        by_cases h : e = a
        · subst h; exact ⟨b, hab.symm⟩
        · exact ⟨a, Ne.symm h⟩
      obtain ⟨j, hje⟩ := hj
      exact ⟨fun g ↦ if g = e then 1 else if g = j then -1 else 0,
        Or.inr ⟨⟨e, by simp⟩, ⟨j, by simp [hje]⟩⟩, by simp⟩
  · rcases SignType.trichotomy s with rfl | rfl | rfl
    · exact ⟨fun g ↦ if g = e then 1 else if g = f then -1 else 0,
        Or.inr ⟨⟨e, by simp⟩, ⟨f, by simp [hef.symm]⟩⟩, by simp [hef.symm]⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · have hk : ∃ k : E, k ≠ e ∧ k ≠ f := by
        by_cases hae : a = e
        · by_cases hbf : b = f
          · exact ⟨c, hae ▸ hac.symm, hbf ▸ hbc.symm⟩
          · exact ⟨b, hae ▸ hab.symm, hbf⟩
        · by_cases haf : a = f
          · by_cases hbe : b = e
            · exact ⟨c, hbe ▸ hbc.symm, haf ▸ hac.symm⟩
            · exact ⟨b, hbe, haf ▸ hab.symm⟩
          · exact ⟨a, hae, haf⟩
      obtain ⟨k, hke, hkf⟩ := hk
      exact ⟨fun g ↦ if g = e then 1 else if g = f then 1 else if g = k then -1 else 0,
        Or.inr ⟨⟨e, by simp⟩, ⟨k, by simp [hke, hkf]⟩⟩, by simp [hef.symm]⟩

/-- `directedCircuit E` is simple if and only if `E` is empty or has at least three distinct
elements (`|E| ∉ {1, 2}`). -/
theorem isSimple_directedCircuit_iff (E : Type*) :
    (directedCircuit E).IsSimple ↔
      IsEmpty E ∨ ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro h
    by_cases hne : Nonempty E
    · right
      obtain ⟨a⟩ := hne
      obtain ⟨X, hX, hXa⟩ := h.1 a 1
      rcases hX with rfl | ⟨-, ⟨b, hXb⟩⟩
      · simp at hXa
      · have hab : a ≠ b := fun heq ↦ by
          rw [← heq, hXa] at hXb
          cases hXb
        obtain ⟨Y, hY, hYab⟩ := h.2 a b hab 1
        rcases hY with rfl | ⟨⟨i, hYi⟩, ⟨j, hYj⟩⟩
        · simp at hYab
        · have hYa_ne : Y a ≠ 0 := fun h0 ↦ by simp [h0] at hYab
          rcases SignType.trichotomy (Y a) with hYa | hYa | hYa
          · have hYb : Y b = -1 := by
              rcases SignType.trichotomy (Y b) with hb | hb | hb
              · exact hb
              · simp [hb] at hYab
              · rw [hYa, hb] at hYab; cases hYab
            refine ⟨a, b, i, hab, fun hia ↦ ?_, fun hib ↦ ?_⟩
            · rw [← hia, hYa] at hYi; cases hYi
            · rw [← hib, hYb] at hYi; cases hYi
          · exact False.elim (hYa_ne hYa)
          · have hYb : Y b = 1 := by
              rcases SignType.trichotomy (Y b) with hb | hb | hb
              · rw [hYa, hb] at hYab; cases hYab
              · simp [hb] at hYab
              · exact hb
            refine ⟨a, b, j, hab, fun hja ↦ ?_, fun hjb ↦ ?_⟩
            · rw [← hja, hYa] at hYj; cases hYj
            · rw [← hjb, hYb] at hYj; cases hYj
    · left
      exact not_nonempty_iff.mp hne
  · rintro (hE | h3)
    · exact ⟨fun e ↦ hE.elim e, fun e ↦ hE.elim e⟩
    · exact isSimple_directedCircuit h3

/-- On `Bool`, `directedCircuit Bool` is not simple because `X false * X true ≠ 1` for every
covector `X ∈ directedCircuit Bool`. -/
theorem not_isSimple_directedCircuit_bool : ¬ (directedCircuit Bool).IsSimple := by
  rintro ⟨-, hp⟩
  obtain ⟨X, hX, hmul⟩ := hp false true (by decide) 1
  rcases hX with rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · simp at hmul
  · cases i <;> cases j
    · rw [hi] at hj; cases hj
    · rw [hi, hj] at hmul; cases hmul
    · rw [hi, hj] at hmul; cases hmul
    · rw [hi] at hj; cases hj

/-- On `Fin 2`, `directedCircuit (Fin 2)` is not simple. -/
theorem not_isSimple_directedCircuit_finTwo : ¬ (directedCircuit (Fin 2)).IsSimple := by
  rintro ⟨-, hp⟩
  obtain ⟨X, hX, hmul⟩ := hp 0 1 (by decide) 1
  rcases hX with rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · simp at hmul
  · have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl
    · rw [hi] at hj; cases hj
    · rw [hi, hj] at hmul; cases hmul
    · rw [hi, hj] at hmul; cases hmul
    · rw [hi] at hj; cases hj

/-- The antipodal two-vector family `{allPos (Fin 2), allNeg (Fin 2)}` satisfies
Face Symmetry `(FS)` yet fails Strong Elimination `(SE)`. -/
theorem not_hasStrongElimination_antipodalTwo :
    HasFaceSymmetry ({allPos (Fin 2), allNeg (Fin 2)} : Set (Fin 2 → SignType)) ∧
      ¬ HasStrongElimination ({allPos (Fin 2), allNeg (Fin 2)} : Set (Fin 2 → SignType)) := by
  constructor
  · rintro X (rfl | rfl) Y _
    · left; ext e; simp
    · right; ext e; simp
  · intro hSE
    have h1 : allPos (Fin 2) ∈ ({allPos (Fin 2), allNeg (Fin 2)} : Set (Fin 2 → SignType)) :=
      Or.inl rfl
    have h2 : allNeg (Fin 2) ∈ ({allPos (Fin 2), allNeg (Fin 2)} : Set (Fin 2 → SignType)) :=
      Or.inr rfl
    have hsep : (0 : Fin 2) ∈ separator (allPos (Fin 2)) (allNeg (Fin 2)) := by
      simp
    obtain ⟨Z, hZ, hZ0, -⟩ := hSE _ h1 _ h2 0 hsep
    rcases hZ with rfl | rfl <;> simp at hZ0

end CanonicalWitnesses

end CovectorComplex

end PaperLib
