module

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic

/-!
# Biderivations, Symmetric/Skew-Symmetric Splitting, and Inner Biderivations

Foundational theory of biderivations, symmetric and skew-symmetric biderivation submodules,
one-sided derivation criteria, characteristic-away-from-`2` direct-sum decomposition, and
associative inner commutator biderivations over arbitrary nonassociative and associative rings and
algebras, building on `NonAssocRing.commCenter`, `NonAssocRing.IsCentroidMap`, and
`TauCeti.derivationLieAlgebra`.

1. **Biderivations**: `PaperLib.NonAssocRing.IsBiderivation` and
   `PaperLib.NonAssocRing.biderivationSubmodule R A` over arbitrary non-unital nonassociative
   algebras, stability under `LinearMap.flip` and post-composition with centroid maps, bridge to
   `TauCeti.derivationLieAlgebra R A`, and annihilation of `1` in unital nonassociative rings.
2. **Symmetric and skew-symmetric biderivations**: `PaperLib.NonAssocRing.IsSymmBiderivation`,
   `PaperLib.NonAssocRing.IsSkewBiderivation`, `PaperLib.NonAssocRing.symmBiderivationSubmodule`,
   and `PaperLib.NonAssocRing.skewBiderivationSubmodule`, left- and right-slot one-sided derivation
   criteria reducing the two-variable Leibniz law to one argument, symmetrization
   `PaperLib.NonAssocRing.symmetrizeBilin` and skew-symmetrization
   `PaperLib.NonAssocRing.skewSymmetrizeBilin`, and unique decomposition / internal direct-sum
   splitting when `2` is invertible in `R`.
3. **Associative inner commutator biderivations**: `PaperLib.NonAssocRing.commutatorBideriv R A`
   sending `(x, y) ↦ x * y - y * x` and `PaperLib.NonAssocRing.innerBideriv R A c` sending
   `(x, y) ↦ c * (x * y - y * x)` over arbitrary (not necessarily unital) associative `R`-algebras,
   characteristic-free alternating vanishing on the diagonal, skew-symmetric biderivation property
   whenever `c ∈ commCenter R A`, and unital specializations for `1`, `r • 1`, and
   `Subalgebra.center R A`.

## Main definitions

- `PaperLib.NonAssocRing.IsBiderivation`, `PaperLib.NonAssocRing.biderivationSubmodule`
- `PaperLib.NonAssocRing.IsSymmBiderivation`, `PaperLib.NonAssocRing.symmetrizeBilin`,
  `PaperLib.NonAssocRing.symmBiderivationSubmodule`
- `PaperLib.NonAssocRing.IsSkewBiderivation`, `PaperLib.NonAssocRing.skewSymmetrizeBilin`,
  `PaperLib.NonAssocRing.skewBiderivationSubmodule`
- `PaperLib.NonAssocRing.commutatorBideriv`, `PaperLib.NonAssocRing.innerBideriv`

## Main results

- `PaperLib.NonAssocRing.isBiderivation_iff_mem_derivationLieAlgebra`
- `PaperLib.NonAssocRing.isSymmBiderivation_iff_mem_derivationLieAlgebra`,
  `PaperLib.NonAssocRing.isSymmBiderivation_iff_flip_mem_derivationLieAlgebra`,
  `PaperLib.NonAssocRing.isSkewBiderivation_iff_mem_derivationLieAlgebra`,
  `PaperLib.NonAssocRing.isSkewBiderivation_iff_flip_mem_derivationLieAlgebra`
- `PaperLib.NonAssocRing.eq_invOf_two_smul_symmetrize_add_skewSymmetrize`,
  `PaperLib.NonAssocRing.disjoint_symmBiderivationSubmodule_skewBiderivationSubmodule`,
  `PaperLib.NonAssocRing.sup_symmBiderivationSubmodule_skewBiderivationSubmodule`,
  `PaperLib.NonAssocRing.existsUnique_isSymmBiderivation_add_isSkewBiderivation`
- `PaperLib.NonAssocRing.commutatorBideriv_self`,
  `PaperLib.NonAssocRing.isSkewBiderivation_commutatorBideriv`,
  `PaperLib.NonAssocRing.isBiderivation_commutatorBideriv`,
  `PaperLib.NonAssocRing.innerBideriv_self`,
  `PaperLib.NonAssocRing.isSkewBiderivation_innerBideriv_of_mem_commCenter`,
  `PaperLib.NonAssocRing.isBiderivation_innerBideriv_of_mem_commCenter`,
  `PaperLib.NonAssocRing.innerBideriv_one`, `PaperLib.NonAssocRing.innerBideriv_smul_one`,
  `PaperLib.NonAssocRing.isSkewBiderivation_smul_commutatorBideriv`,
  `PaperLib.NonAssocRing.isSkewBiderivation_innerBideriv_of_mem_center`,
  `PaperLib.NonAssocRing.isBiderivation_innerBideriv_of_mem_center`

## References

- M. Brešar, *On Generalized Biderivations and Related Maps*, Journal of Algebra **172** (1995),
  764–786, DOI: 10.1006/jabr.1995.1069.
- M. Brešar, W. S. Martindale, and C. R. Miers, *Centralizing Maps in Prime Rings with Involution*,
  Journal of Algebra **161** (1993), 342–357, DOI: 10.1006/jabr.1993.1223.
- M. Brešar, *Commuting maps: a survey*, Taiwanese Journal of Mathematics **8** (2004), 361–397,
  DOI: 10.11650/twjm/1500407660.
- M. Brešar, M. A. Chebotar, and W. S. Martindale, *Functional Identities*, Birkhäuser, Basel,
  2007, DOI: 10.1007/978-3-7643-7796-0.
- M. Brešar, *Introduction to Noncommutative Algebra*, Springer, Cham, 2014,
  DOI: 10.1007/978-3-319-08693-4.
* Hassan Oubba, *Local, 2-local derivations and biderivations on 3-parameter generalized
  quaternion*, arXiv:2511.18026 (2025) (source licensed under CC0 1.0).

## Tags

biderivation, symmetric biderivation, skew-symmetric biderivation, inner biderivation,
nonassociative algebra
-/

public section

namespace PaperLib.NonAssocRing

open _root_.NonAssocRing

/-! ### 1. Biderivations -/

section BiderivationDefs

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-bilinear map `δ : A →ₗ[R] A →ₗ[R] A` on a nonassociative `R`-algebra `A` is a
*biderivation* if it satisfies the Leibniz rule in each argument:
`δ (x * y) z = x * δ y z + δ x z * y` and `δ x (y * z) = δ x y * z + y * δ x z` for all
`x, y, z : A`. -/
def IsBiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A, δ (x * y) z = x * δ y z + δ x z * y ∧ δ x (y * z) = δ x y * z + y * δ x z

/-- Propositional unfolding of `PaperLib.NonAssocRing.IsBiderivation`. -/
theorem isBiderivation_def (δ : A →ₗ[R] A →ₗ[R] A) :
    IsBiderivation δ =
      (∀ x y z : A, δ (x * y) z = x * δ y z + δ x z * y ∧ δ x (y * z) = δ x y * z + y * δ x z) :=
  by rfl

/-- Characterization of `PaperLib.NonAssocRing.IsBiderivation`. -/
@[grind =]
theorem isBiderivation_iff {δ : A →ₗ[R] A →ₗ[R] A} :
    IsBiderivation δ ↔
      ∀ x y z : A, δ (x * y) z = x * δ y z + δ x z * y ∧ δ x (y * z) = δ x y * z + y * δ x z :=
  Iff.rfl

/-- Left Leibniz rule for a biderivation: `δ (x * y) z = x * δ y z + δ x z * y`. -/
theorem IsBiderivation.map_mul_left {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ)
    (x y z : A) : δ (x * y) z = x * δ y z + δ x z * y := (hδ x y z).1

/-- Right Leibniz rule for a biderivation: `δ x (y * z) = δ x y * z + y * δ x z`. -/
theorem IsBiderivation.map_mul_right {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ)
    (x y z : A) : δ x (y * z) = δ x y * z + y * δ x z := (hδ x y z).2

/-- The zero bilinear map is a biderivation. -/
theorem isBiderivation_zero : IsBiderivation (0 : A →ₗ[R] A →ₗ[R] A) := fun _ _ _ ↦ by simp

/-- The sum of two biderivations is a biderivation. -/
theorem IsBiderivation.add {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsBiderivation δ₁) (h₂ : IsBiderivation δ₂) : IsBiderivation (δ₁ + δ₂) :=
  fun x y z ↦
    ⟨by simp only [LinearMap.add_apply, h₁.map_mul_left, h₂.map_mul_left, mul_add, add_mul]; ac_rfl,
      by simp only [LinearMap.add_apply, h₁.map_mul_right, h₂.map_mul_right, mul_add, add_mul]
         ac_rfl⟩

/-- Swapping the two arguments of a biderivation via `LinearMap.flip` yields a biderivation. -/
theorem IsBiderivation.flip {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ) :
    IsBiderivation δ.flip := fun x y z ↦ by
  simp only [LinearMap.flip_apply]
  exact ⟨(hδ.map_mul_right z x y).trans (add_comm _ _),
    (hδ.map_mul_left y z x).trans (add_comm _ _)⟩

/-- `δ.flip` is a biderivation if and only if `δ` is a biderivation. -/
theorem isBiderivation_flip_iff {δ : A →ₗ[R] A →ₗ[R] A} :
    IsBiderivation δ.flip ↔ IsBiderivation δ :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Post-composing a biderivation with an `R`-linear centroid map yields a biderivation. -/
theorem IsBiderivation.compr₂_of_isCentroidMap {δ : A →ₗ[R] A →ₗ[R] A} {φ : A →ₗ[R] A}
    (hδ : IsBiderivation δ) (hφ : IsCentroidMap φ) :
    IsBiderivation (δ.compr₂ φ) := fun x y z ↦ by
  simp only [LinearMap.compr₂_apply]
  exact ⟨by rw [hδ.map_mul_left, map_add, hφ.map_mul_left, hφ.map_mul_right],
    by rw [hδ.map_mul_right, map_add, hφ.map_mul_right, hφ.map_mul_left]⟩

end BiderivationDefs

section BiderivationSubmoduleAndRing

variable {R A : Type*}

/-- A scalar multiple of a biderivation is a biderivation. -/
theorem IsBiderivation.smul [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (r : R) {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsBiderivation δ) : IsBiderivation (r • δ) := fun x y z ↦
  ⟨by simp only [LinearMap.smul_apply, hδ.map_mul_left, smul_add, mul_smul_comm, smul_mul_assoc],
    by simp only [LinearMap.smul_apply, hδ.map_mul_right, smul_add, smul_mul_assoc, mul_smul_comm]⟩

/-- The negation of a biderivation is a biderivation. -/
theorem IsBiderivation.neg [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ) : IsBiderivation (-δ) := fun x y z ↦
  ⟨by simp only [LinearMap.neg_apply, hδ.map_mul_left, mul_neg, neg_mul, neg_add_rev]; abel,
    by simp only [LinearMap.neg_apply, hδ.map_mul_right, neg_mul, mul_neg, neg_add_rev]; abel⟩

/-- The difference of two biderivations is a biderivation. -/
theorem IsBiderivation.sub [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
    {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A} (h₁ : IsBiderivation δ₁) (h₂ : IsBiderivation δ₂) :
    IsBiderivation (δ₁ - δ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The `R`-submodule of all biderivations of `A` inside `A →ₗ[R] A →ₗ[R] A`. -/
def biderivationSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {δ | IsBiderivation δ}
  zero_mem' := isBiderivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hδ := hδ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.biderivationSubmodule`. -/
theorem biderivationSubmodule_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (biderivationSubmodule R A : Set (A →ₗ[R] A →ₗ[R] A)) = {δ | IsBiderivation δ} := by rfl

/-- Membership characterization for `PaperLib.NonAssocRing.biderivationSubmodule`. -/
@[simp, grind =]
theorem mem_biderivationSubmodule_iff [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {δ : A →ₗ[R] A →ₗ[R] A} :
    δ ∈ biderivationSubmodule R A ↔ IsBiderivation δ := Iff.rfl

/-- In a unital nonassociative ring, a biderivation vanishes when its first argument is `1`. -/
theorem IsBiderivation.map_one_left [CommSemiring R] [NonAssocRing A] [Module R A]
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ) (y : A) : δ 1 y = 0 := by
  have h := hδ.map_mul_left 1 1 y
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (by rw [← h, add_zero])

/-- In a unital nonassociative ring, a biderivation vanishes when its second argument is `1`. -/
theorem IsBiderivation.map_one_right [CommSemiring R] [NonAssocRing A] [Module R A]
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ) (x : A) : δ x 1 = 0 := by
  have h := hδ.map_mul_right x 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (by rw [← h, add_zero])

end BiderivationSubmoduleAndRing

section BiderivationLieAlgebraBridge

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Fixing the first argument `x` of a biderivation yields a derivation in
`TauCeti.derivationLieAlgebra R A`. -/
theorem IsBiderivation.apply_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsBiderivation δ) (x : A) :
    δ x ∈ TauCeti.derivationLieAlgebra R A :=
  TauCeti.mem_derivationLieAlgebra.mpr fun y z ↦ hδ.map_mul_right x y z

/-- Fixing the second argument `y` of a biderivation via `δ.flip y` yields a derivation in
`TauCeti.derivationLieAlgebra R A`. -/
theorem IsBiderivation.flip_apply_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsBiderivation δ) (y : A) :
    δ.flip y ∈ TauCeti.derivationLieAlgebra R A :=
  hδ.flip.apply_mem_derivationLieAlgebra y

/-- An `R`-bilinear map `δ` is a biderivation if and only if both `δ x` and `δ.flip y` belong to
`TauCeti.derivationLieAlgebra R A` for all `x, y : A`. -/
theorem isBiderivation_iff_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A} :
    IsBiderivation δ ↔
      (∀ x : A, δ x ∈ TauCeti.derivationLieAlgebra R A) ∧
        (∀ y : A, δ.flip y ∈ TauCeti.derivationLieAlgebra R A) := by
  refine ⟨fun hδ ↦ ⟨hδ.apply_mem_derivationLieAlgebra, hδ.flip_apply_mem_derivationLieAlgebra⟩,
    fun ⟨hr, hl⟩ x y z ↦ ?_⟩
  have h1 := TauCeti.mem_derivationLieAlgebra.mp (hl z) x y
  have h2 := TauCeti.mem_derivationLieAlgebra.mp (hr x) y z
  simp only [LinearMap.flip_apply] at h1
  exact ⟨h1.trans (add_comm _ _), h2⟩

end BiderivationLieAlgebraBridge

/-! ### 2. Symmetric and skew-symmetric biderivations and direct-sum decomposition -/

section SymmBiderivation

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-bilinear map `δ : A →ₗ[R] A →ₗ[R] A` is a *symmetric biderivation* if it is a
biderivation satisfying `δ x y = δ y x` for all `x, y : A`. -/
def IsSymmBiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsBiderivation δ ∧ ∀ x y : A, δ x y = δ y x

/-- Propositional unfolding of `PaperLib.NonAssocRing.IsSymmBiderivation`. -/
theorem isSymmBiderivation_def (δ : A →ₗ[R] A →ₗ[R] A) :
    IsSymmBiderivation δ = (IsBiderivation δ ∧ ∀ x y : A, δ x y = δ y x) := by rfl

/-- Characterization of `PaperLib.NonAssocRing.IsSymmBiderivation`. -/
@[grind =]
theorem isSymmBiderivation_iff {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSymmBiderivation δ ↔ IsBiderivation δ ∧ ∀ x y : A, δ x y = δ y x := Iff.rfl

/-- Every symmetric biderivation is a biderivation. -/
theorem IsSymmBiderivation.isBiderivation {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSymmBiderivation δ) :
    IsBiderivation δ := hδ.1

/-- Symmetry identity `δ x y = δ y x` for a symmetric biderivation. -/
theorem IsSymmBiderivation.symm {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSymmBiderivation δ) (x y : A) :
    δ x y = δ y x := hδ.2 x y

/-- A symmetric biderivation is invariant under `LinearMap.flip`. -/
theorem IsSymmBiderivation.flip_eq {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSymmBiderivation δ) :
    δ.flip = δ := LinearMap.ext₂ fun x y ↦ hδ.symm y x

/-- The zero bilinear map is a symmetric biderivation. -/
theorem isSymmBiderivation_zero : IsSymmBiderivation (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨isBiderivation_zero, fun _ _ ↦ rfl⟩

/-- The sum of two symmetric biderivations is a symmetric biderivation. -/
theorem IsSymmBiderivation.add {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsSymmBiderivation δ₁) (h₂ : IsSymmBiderivation δ₂) :
    IsSymmBiderivation (δ₁ + δ₂) :=
  ⟨h₁.1.add h₂.1, fun x y ↦ by simp only [LinearMap.add_apply, h₁.symm x y, h₂.symm x y]⟩

/-- The *symmetrization* `δ + δ.flip` of a bilinear map `δ : A →ₗ[R] A →ₗ[R] A`. -/
def symmetrizeBilin (δ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := δ + δ.flip

/-- Unfolding definition of `PaperLib.NonAssocRing.symmetrizeBilin`. -/
theorem symmetrizeBilin_def (δ : A →ₗ[R] A →ₗ[R] A) : symmetrizeBilin δ = δ + δ.flip := by rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.symmetrizeBilin`. -/
@[simp, grind =]
theorem symmetrizeBilin_apply (δ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    symmetrizeBilin δ x y = δ x y + δ y x := by rfl

/-- The symmetrization of any biderivation is a symmetric biderivation. -/
theorem IsBiderivation.isSymmBiderivation_symmetrizeBilin {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsBiderivation δ) : IsSymmBiderivation (symmetrizeBilin δ) :=
  ⟨hδ.add hδ.flip, fun x y ↦ add_comm (δ x y) (δ y x)⟩

end SymmBiderivation

section SymmBiderivationSubmodule

/-- A scalar multiple of a symmetric biderivation is a symmetric biderivation. -/
theorem IsSymmBiderivation.smul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (r : R)
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSymmBiderivation δ) : IsSymmBiderivation (r • δ) :=
  ⟨hδ.1.smul r, fun x y ↦ by simp only [LinearMap.smul_apply, hδ.symm x y]⟩

/-- The negation of a symmetric biderivation is a symmetric biderivation. -/
theorem IsSymmBiderivation.neg {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A]
    [Module R A] {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSymmBiderivation δ) :
    IsSymmBiderivation (-δ) :=
  ⟨hδ.1.neg, fun x y ↦ by simp only [LinearMap.neg_apply, hδ.symm x y]⟩

/-- The difference of two symmetric biderivations is a symmetric biderivation. -/
theorem IsSymmBiderivation.sub {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A]
    [Module R A] {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsSymmBiderivation δ₁) (h₂ : IsSymmBiderivation δ₂) :
    IsSymmBiderivation (δ₁ - δ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The `R`-submodule of symmetric biderivations of `A` inside `A →ₗ[R] A →ₗ[R] A`. -/
def symmBiderivationSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {δ | IsSymmBiderivation δ}
  zero_mem' := isSymmBiderivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hδ := hδ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.symmBiderivationSubmodule`. -/
theorem symmBiderivationSubmodule_def (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (symmBiderivationSubmodule R A : Set (A →ₗ[R] A →ₗ[R] A)) =
      {δ | IsSymmBiderivation δ} := by rfl

/-- Membership characterization for `PaperLib.NonAssocRing.symmBiderivationSubmodule`. -/
@[simp, grind =]
theorem mem_symmBiderivationSubmodule_iff {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {δ : A →ₗ[R] A →ₗ[R] A} :
    δ ∈ symmBiderivationSubmodule R A ↔ IsSymmBiderivation δ := Iff.rfl

/-- The symmetric biderivation submodule is contained in the full biderivation submodule. -/
theorem symmBiderivationSubmodule_le_biderivationSubmodule (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    symmBiderivationSubmodule R A ≤ biderivationSubmodule R A :=
  fun _ hδ ↦ hδ.1

end SymmBiderivationSubmodule

section SkewBiderivation

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An `R`-bilinear map `δ : A →ₗ[R] A →ₗ[R] A` is a *skew-symmetric biderivation* if it is a
biderivation satisfying `δ x y = -δ y x` for all `x, y : A`. -/
def IsSkewBiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsBiderivation δ ∧ ∀ x y : A, δ x y = -δ y x

/-- Propositional unfolding of `PaperLib.NonAssocRing.IsSkewBiderivation`. -/
theorem isSkewBiderivation_def (δ : A →ₗ[R] A →ₗ[R] A) :
    IsSkewBiderivation δ = (IsBiderivation δ ∧ ∀ x y : A, δ x y = -δ y x) := by rfl

/-- Characterization of `PaperLib.NonAssocRing.IsSkewBiderivation`. -/
@[grind =]
theorem isSkewBiderivation_iff {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSkewBiderivation δ ↔ IsBiderivation δ ∧ ∀ x y : A, δ x y = -δ y x := Iff.rfl

/-- Every skew-symmetric biderivation is a biderivation. -/
theorem IsSkewBiderivation.isBiderivation {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) :
    IsBiderivation δ := hδ.1

/-- Skew-symmetry identity `δ x y = -δ y x` for a skew-symmetric biderivation. -/
theorem IsSkewBiderivation.skew {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) (x y : A) :
    δ x y = -δ y x := hδ.2 x y

/-- Applying `LinearMap.flip` to a skew-symmetric biderivation negates it. -/
theorem IsSkewBiderivation.flip_eq_neg {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) :
    δ.flip = -δ := LinearMap.ext₂ fun x y ↦ hδ.skew y x

/-- For any skew-symmetric biderivation `δ`, `(2 : R) • δ x x = 0`. -/
theorem IsSkewBiderivation.two_smul_apply_self {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsSkewBiderivation δ) (x : A) : (2 : R) • δ x x = 0 := by
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp (hδ.skew x x)

/-- The zero bilinear map is a skew-symmetric biderivation. -/
theorem isSkewBiderivation_zero : IsSkewBiderivation (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨isBiderivation_zero, fun _ _ ↦ by simp⟩

/-- The sum of two skew-symmetric biderivations is a skew-symmetric biderivation. -/
theorem IsSkewBiderivation.add {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsSkewBiderivation δ₁) (h₂ : IsSkewBiderivation δ₂) :
    IsSkewBiderivation (δ₁ + δ₂) :=
  ⟨h₁.1.add h₂.1, fun x y ↦ by simp only [LinearMap.add_apply, h₁.skew x y, h₂.skew x y]; abel⟩

/-- The negation of a skew-symmetric biderivation is a skew-symmetric biderivation. -/
theorem IsSkewBiderivation.neg {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) :
    IsSkewBiderivation (-δ) :=
  ⟨hδ.1.neg, fun x y ↦ by simp only [LinearMap.neg_apply, hδ.skew x y]⟩

/-- The difference of two skew-symmetric biderivations is a skew-symmetric biderivation. -/
theorem IsSkewBiderivation.sub {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsSkewBiderivation δ₁) (h₂ : IsSkewBiderivation δ₂) :
    IsSkewBiderivation (δ₁ - δ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- The *skew-symmetrization* `δ - δ.flip` of a bilinear map `δ : A →ₗ[R] A →ₗ[R] A`. -/
def skewSymmetrizeBilin (δ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := δ - δ.flip

/-- Unfolding definition of `PaperLib.NonAssocRing.skewSymmetrizeBilin`. -/
theorem skewSymmetrizeBilin_def (δ : A →ₗ[R] A →ₗ[R] A) : skewSymmetrizeBilin δ = δ - δ.flip := by
  rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.skewSymmetrizeBilin`. -/
@[simp, grind =]
theorem skewSymmetrizeBilin_apply (δ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    skewSymmetrizeBilin δ x y = δ x y - δ y x := by rfl

/-- The skew-symmetrization of any biderivation is a skew-symmetric biderivation. -/
theorem IsBiderivation.isSkewBiderivation_skewSymmetrizeBilin {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsBiderivation δ) : IsSkewBiderivation (skewSymmetrizeBilin δ) :=
  ⟨hδ.sub hδ.flip, fun x y ↦ (neg_sub (δ y x) (δ x y)).symm⟩

/-- Post-composing a skew-symmetric biderivation with an `R`-linear centroid map yields a
skew-symmetric biderivation. -/
theorem IsSkewBiderivation.compr₂_of_isCentroidMap {δ : A →ₗ[R] A →ₗ[R] A} {φ : A →ₗ[R] A}
    (hδ : IsSkewBiderivation δ) (hφ : IsCentroidMap φ) :
    IsSkewBiderivation (δ.compr₂ φ) :=
  ⟨hδ.1.compr₂_of_isCentroidMap hφ, fun x y ↦ by
    simp only [LinearMap.compr₂_apply, hδ.skew x y, map_neg]⟩

end SkewBiderivation

section SkewBiderivationSubmodule

/-- A scalar multiple of a skew-symmetric biderivation is a skew-symmetric biderivation. -/
theorem IsSkewBiderivation.smul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (r : R)
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) :
    IsSkewBiderivation (r • δ) :=
  ⟨hδ.1.smul r, fun x y ↦ by simp only [LinearMap.smul_apply, hδ.skew x y, smul_neg]⟩

/-- The `R`-submodule of skew-symmetric biderivations of `A` inside `A →ₗ[R] A →ₗ[R] A`. -/
def skewBiderivationSubmodule (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {δ | IsSkewBiderivation δ}
  zero_mem' := isSkewBiderivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hδ := hδ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.skewBiderivationSubmodule`. -/
theorem skewBiderivationSubmodule_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (skewBiderivationSubmodule R A : Set (A →ₗ[R] A →ₗ[R] A)) =
      {δ | IsSkewBiderivation δ} := by rfl

/-- Membership characterization for `PaperLib.NonAssocRing.skewBiderivationSubmodule`. -/
@[simp, grind =]
theorem mem_skewBiderivationSubmodule_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {δ : A →ₗ[R] A →ₗ[R] A} :
    δ ∈ skewBiderivationSubmodule R A ↔ IsSkewBiderivation δ := Iff.rfl

/-- The skew-symmetric biderivation submodule is contained in the full biderivation submodule. -/
theorem skewBiderivationSubmodule_le_biderivationSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    skewBiderivationSubmodule R A ≤ biderivationSubmodule R A :=
  fun _ hδ ↦ hδ.1

end SkewBiderivationSubmodule

section OneSidedBiderivationCriteria

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- One-sided derivation criterion for symmetric biderivations (fixing the first argument): an
`R`-bilinear map `δ` is a symmetric biderivation if and only if `δ` is symmetric (`δ x y = δ y x`)
and `δ x` is a derivation of `A` for every `x : A`. -/
theorem isSymmBiderivation_iff_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSymmBiderivation δ ↔
      (∀ x y : A, δ x y = δ y x) ∧ ∀ x : A, δ x ∈ TauCeti.derivationLieAlgebra R A := by
  refine ⟨fun hδ ↦ ⟨hδ.2, hδ.1.apply_mem_derivationLieAlgebra⟩, fun ⟨hsymm, hder⟩ ↦ ?_⟩
  refine ⟨isBiderivation_iff_mem_derivationLieAlgebra.mpr ⟨hder, fun y ↦ ?_⟩, hsymm⟩
  have heq : δ.flip y = δ y := LinearMap.ext fun x ↦ hsymm x y
  rw [heq]
  exact hder y

/-- One-sided derivation criterion for symmetric biderivations (fixing the second argument): an
`R`-bilinear map `δ` is a symmetric biderivation if and only if `δ` is symmetric (`δ x y = δ y x`)
and `δ.flip y` is a derivation of `A` for every `y : A`. -/
theorem isSymmBiderivation_iff_flip_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSymmBiderivation δ ↔
      (∀ x y : A, δ x y = δ y x) ∧ ∀ y : A, δ.flip y ∈ TauCeti.derivationLieAlgebra R A := by
  refine ⟨fun hδ ↦ ⟨hδ.2, hδ.1.flip_apply_mem_derivationLieAlgebra⟩, fun ⟨hsymm, hder⟩ ↦ ?_⟩
  refine ⟨isBiderivation_iff_mem_derivationLieAlgebra.mpr ⟨fun x ↦ ?_, hder⟩, hsymm⟩
  have heq : δ x = δ.flip x := LinearMap.ext fun y ↦ hsymm x y
  rw [heq]
  exact hder x

/-- One-sided derivation criterion for skew-symmetric biderivations (fixing the first argument): an
`R`-bilinear map `δ` is a skew-symmetric biderivation if and only if `δ` is skew-symmetric
(`δ x y = -δ y x`) and `δ x` is a derivation of `A` for every `x : A`. -/
theorem isSkewBiderivation_iff_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSkewBiderivation δ ↔
      (∀ x y : A, δ x y = -δ y x) ∧ ∀ x : A, δ x ∈ TauCeti.derivationLieAlgebra R A := by
  refine ⟨fun hδ ↦ ⟨hδ.2, hδ.1.apply_mem_derivationLieAlgebra⟩, fun ⟨hskew, hder⟩ ↦ ?_⟩
  refine ⟨isBiderivation_iff_mem_derivationLieAlgebra.mpr ⟨hder, fun y ↦ ?_⟩, hskew⟩
  have heq : δ.flip y = -δ y := LinearMap.ext fun x ↦ hskew x y
  rw [heq]
  exact neg_mem (hder y)

/-- One-sided derivation criterion for skew-symmetric biderivations (fixing the second argument): an
`R`-bilinear map `δ` is a skew-symmetric biderivation if and only if `δ` is skew-symmetric
(`δ x y = -δ y x`) and `δ.flip y` is a derivation of `A` for every `y : A`. -/
theorem isSkewBiderivation_iff_flip_mem_derivationLieAlgebra {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSkewBiderivation δ ↔
      (∀ x y : A, δ x y = -δ y x) ∧ ∀ y : A, δ.flip y ∈ TauCeti.derivationLieAlgebra R A := by
  refine ⟨fun hδ ↦ ⟨hδ.2, hδ.1.flip_apply_mem_derivationLieAlgebra⟩, fun ⟨hskew, hder⟩ ↦ ?_⟩
  refine ⟨isBiderivation_iff_mem_derivationLieAlgebra.mpr ⟨fun x ↦ ?_, hder⟩, hskew⟩
  have heq : δ x = -δ.flip x := LinearMap.ext fun y ↦ hskew x y
  rw [heq]
  exact neg_mem (hder x)

end OneSidedBiderivationCriteria

section InvertibleTwoSplit

/-- When `2` is invertible in `R`, every bilinear map `δ : A →ₗ[R] A →ₗ[R] A` decomposes as
`(⅟2) • symmetrizeBilin δ + (⅟2) • skewSymmetrizeBilin δ`. -/
theorem eq_invOf_two_smul_symmetrize_add_skewSymmetrize {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [Invertible (2 : R)]
    (δ : A →ₗ[R] A →ₗ[R] A) :
    δ = (⅟(2 : R)) • symmetrizeBilin δ + (⅟(2 : R)) • skewSymmetrizeBilin δ := by
  ext x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, symmetrizeBilin_apply,
    skewSymmetrizeBilin_apply, ← smul_add]
  have h2 : δ x y + δ y x + (δ x y - δ y x) = (2 : R) • δ x y := by
    rw [two_smul]
    abel
  rw [h2, smul_smul, invOf_mul_self, one_smul]

/-- When `2` is invertible in `R`, every skew-symmetric biderivation is alternating
(`δ x x = 0`). -/
theorem IsSkewBiderivation.apply_self_eq_zero {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [Invertible (2 : R)]
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsSkewBiderivation δ) (x : A) :
    δ x x = 0 := by
  have h := congrArg ((⅟(2 : R)) • ·) (hδ.two_smul_apply_self x)
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

/-- When `2` is invertible in `R`, `symmBiderivationSubmodule R A` and
`skewBiderivationSubmodule R A` have trivial intersection. -/
theorem disjoint_symmBiderivationSubmodule_skewBiderivationSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Invertible (2 : R)] :
    Disjoint (symmBiderivationSubmodule R A) (skewBiderivationSubmodule R A) := by
  rw [Submodule.disjoint_def]
  intro δ hsymm hskew
  ext x y
  have h1 : δ x y + δ y x = (2 : R) • δ x y := by rw [hsymm.2 y x, ← two_smul R (δ x y)]
  have h2 : δ x y + δ y x = 0 := by rw [hskew.2 x y, neg_add_cancel]
  have h := congrArg ((⅟(2 : R)) • ·) (h1.symm.trans h2)
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero, LinearMap.zero_apply] using h

/-- When `2` is invertible in `R`, the symmetric and skew-symmetric biderivation submodules span
`biderivationSubmodule R A`. -/
theorem sup_symmBiderivationSubmodule_skewBiderivationSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Invertible (2 : R)] :
    symmBiderivationSubmodule R A ⊔ skewBiderivationSubmodule R A =
      biderivationSubmodule R A := by
  refine le_antisymm
    (sup_le (symmBiderivationSubmodule_le_biderivationSubmodule R A)
      (skewBiderivationSubmodule_le_biderivationSubmodule R A))
    fun δ hδ ↦ ?_
  rw [eq_invOf_two_smul_symmetrize_add_skewSymmetrize δ]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ hδ.isSymmBiderivation_symmetrizeBilin)
    (Submodule.smul_mem _ _ hδ.isSkewBiderivation_skewSymmetrizeBilin)

/-- When `2` is invertible in `R`, every biderivation `δ` decomposes uniquely as `δ = δ₁ + δ₂`
with `δ₁` a symmetric biderivation and `δ₂` a skew-symmetric biderivation. -/
theorem existsUnique_isSymmBiderivation_add_isSkewBiderivation {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Invertible (2 : R)] {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsBiderivation δ) :
    ∃! p : (A →ₗ[R] A →ₗ[R] A) × (A →ₗ[R] A →ₗ[R] A),
      IsSymmBiderivation p.1 ∧ IsSkewBiderivation p.2 ∧ δ = p.1 + p.2 := by
  refine ⟨((⅟(2 : R)) • symmetrizeBilin δ, (⅟(2 : R)) • skewSymmetrizeBilin δ),
    ⟨hδ.isSymmBiderivation_symmetrizeBilin.smul _,
      hδ.isSkewBiderivation_skewSymmetrizeBilin.smul _,
      eq_invOf_two_smul_symmetrize_add_skewSymmetrize δ⟩, ?_⟩
  rintro ⟨δ₁, δ₂⟩ ⟨h₁, h₂, hsum⟩
  have hdiff : δ₁ - (⅟(2 : R)) • symmetrizeBilin δ =
      (⅟(2 : R)) • skewSymmetrizeBilin δ - δ₂ := by
    have heq : (⅟(2 : R)) • symmetrizeBilin δ + (⅟(2 : R)) • skewSymmetrizeBilin δ = δ₁ + δ₂ :=
      (eq_invOf_two_smul_symmetrize_add_skewSymmetrize δ).symm.trans hsum
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← heq]; ac_rfl)
  have hzero : δ₁ - (⅟(2 : R)) • symmetrizeBilin δ = 0 :=
    (Submodule.disjoint_def.mp
      (disjoint_symmBiderivationSubmodule_skewBiderivationSubmodule R A)) _
      (h₁.sub (hδ.isSymmBiderivation_symmetrizeBilin.smul _))
      (hdiff ▸ ((hδ.isSkewBiderivation_skewSymmetrizeBilin.smul _).sub h₂))
  exact Prod.ext (sub_eq_zero.mp hzero) (sub_eq_zero.mp (hdiff.symm.trans hzero)).symm

end InvertibleTwoSplit

/-! ### 3. Associative inner commutator biderivations -/

section AssociativeInnerBiderivation

/-- The *commutator biderivation* `(x, y) ↦ x * y - y * x` on a (not necessarily unital)
associative `R`-algebra `A`. -/
def commutatorBideriv (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mul R A - (LinearMap.mul R A).flip

/-- Unfolding definition of `PaperLib.NonAssocRing.commutatorBideriv`. -/
theorem commutatorBideriv_def (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    commutatorBideriv R A = LinearMap.mul R A - (LinearMap.mul R A).flip := by rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.commutatorBideriv`. -/
@[simp, grind =]
theorem commutatorBideriv_apply {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x y : A) :
    commutatorBideriv R A x y = x * y - y * x := by rfl

/-- Characteristic-free alternating property of `PaperLib.NonAssocRing.commutatorBideriv`:
`commutatorBideriv R A x x = 0`. -/
@[grind =]
theorem commutatorBideriv_self {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x : A) :
    commutatorBideriv R A x x = 0 :=
  sub_self (x * x)

/-- On any (not necessarily unital) associative `R`-algebra `A`, the commutator
`(x, y) ↦ x * y - y * x` is a skew-symmetric biderivation. -/
theorem isSkewBiderivation_commutatorBideriv (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    IsSkewBiderivation (commutatorBideriv R A) := by
  rw [isSkewBiderivation_iff_mem_derivationLieAlgebra]
  refine ⟨fun x y ↦ (neg_sub (y * x) (x * y)).symm, fun x ↦ ?_⟩
  rw [TauCeti.mem_derivationLieAlgebra]
  intro y z
  simp only [commutatorBideriv_apply, mul_sub, sub_mul, mul_assoc]
  abel

/-- On any (not necessarily unital) associative `R`-algebra `A`, the commutator
`(x, y) ↦ x * y - y * x` is a biderivation. -/
theorem isBiderivation_commutatorBideriv (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    IsBiderivation (commutatorBideriv R A) :=
  (isSkewBiderivation_commutatorBideriv R A).1

/-- Any `R`-scalar multiple of `commutatorBideriv R A` on a (not necessarily unital) associative
`R`-algebra `A` is a skew-symmetric biderivation. -/
theorem isSkewBiderivation_smul_commutatorBideriv (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (r : R) :
    IsSkewBiderivation (r • commutatorBideriv R A) :=
  (isSkewBiderivation_commutatorBideriv R A).smul r

/-- The *inner biderivation* `(x, y) ↦ c * (x * y - y * x)` on a (not necessarily unital)
associative `R`-algebra `A` scaled on the left by `c : A` (a biderivation whenever `c` lies in
`commCenter R A`). -/
def innerBideriv (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (c : A) :
    A →ₗ[R] A →ₗ[R] A :=
  (commutatorBideriv R A).compr₂ (LinearMap.mulLeft R c)

/-- Unfolding definition of `PaperLib.NonAssocRing.innerBideriv`. -/
theorem innerBideriv_def (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (c : A) :
    innerBideriv R A c = (commutatorBideriv R A).compr₂ (LinearMap.mulLeft R c) := by rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.innerBideriv`. -/
@[simp, grind =]
theorem innerBideriv_apply {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (c x y : A) :
    innerBideriv R A c x y = c * (x * y - y * x) := by rfl

/-- Characteristic-free alternating property of `PaperLib.NonAssocRing.innerBideriv`:
`innerBideriv R A c x x = 0`. -/
@[grind =]
theorem innerBideriv_self {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (c x : A) :
    innerBideriv R A c x x = 0 := by
  rw [innerBideriv_apply, sub_self, mul_zero]

/-- For any `c ∈ commCenter R A`, the map `(x, y) ↦ c * (x * y - y * x)` is a skew-symmetric
biderivation of the (not necessarily unital) associative `R`-algebra `A`. -/
theorem isSkewBiderivation_innerBideriv_of_mem_commCenter {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {c : A} (hc : c ∈ commCenter R A) :
    IsSkewBiderivation (innerBideriv R A c) := by
  refine (isSkewBiderivation_commutatorBideriv R A).compr₂_of_isCentroidMap ?_
  rw [isCentroidMap_iff]
  intro x y
  simp only [LinearMap.mulLeft_apply]
  exact ⟨(mul_assoc c x y).symm,
    by rw [← mul_assoc c x y, mem_commCenter_iff.mp hc x, mul_assoc x c y]⟩

/-- For any `c ∈ commCenter R A`, the map `(x, y) ↦ c * (x * y - y * x)` is a biderivation of the
(not necessarily unital) associative `R`-algebra `A`. -/
theorem isBiderivation_innerBideriv_of_mem_commCenter {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {c : A} (hc : c ∈ commCenter R A) :
    IsBiderivation (innerBideriv R A c) :=
  (isSkewBiderivation_innerBideriv_of_mem_commCenter hc).isBiderivation

/-- At `c = 1` in a unital associative `R`-algebra, `innerBideriv R A 1` coincides with
`commutatorBideriv R A`. -/
@[simp, grind =]
theorem innerBideriv_one (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    innerBideriv R A 1 = commutatorBideriv R A := by ext; simp

/-- At `c = r • 1` in a unital associative `R`-algebra, `innerBideriv R A (r • 1)` equals
`r • commutatorBideriv R A`. -/
@[simp, grind =]
theorem innerBideriv_smul_one (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (r : R) :
    innerBideriv R A (r • 1) = r • commutatorBideriv R A := by
  ext x y
  simp

/-- For any `c ∈ Subalgebra.center R A`, the map `(x, y) ↦ c * (x * y - y * x)` is a
skew-symmetric biderivation of the unital associative `R`-algebra `A`. -/
theorem isSkewBiderivation_innerBideriv_of_mem_center {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {c : A} (hc : c ∈ Subalgebra.center R A) :
    IsSkewBiderivation (innerBideriv R A c) :=
  isSkewBiderivation_innerBideriv_of_mem_commCenter
    (mem_commCenter_iff.mpr fun x ↦ (Subalgebra.mem_center_iff.mp hc x).symm)

/-- For any `c ∈ Subalgebra.center R A`, the map `(x, y) ↦ c * (x * y - y * x)` is a biderivation
of the unital associative `R`-algebra `A`. -/
theorem isBiderivation_innerBideriv_of_mem_center {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {c : A} (hc : c ∈ Subalgebra.center R A) :
    IsBiderivation (innerBideriv R A c) :=
  (isSkewBiderivation_innerBideriv_of_mem_center hc).isBiderivation

end AssociativeInnerBiderivation

end PaperLib.NonAssocRing

end
