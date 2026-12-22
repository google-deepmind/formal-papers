module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PreLie
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieModule

/-!
# Pre-Lie Representations, Semidirect Products, and Nijenhuis Deformations

This module develops the coordinate-free theory of representations (bimodules), semidirect
products, and Nijenhuis operator deformations of left-symmetric (left pre-Lie) algebras over an
arbitrary commutative ring `R`, without characteristic or invertibility assumptions. Typeclass
representations (`LeftPreLieAlgebra.IsRepresentation`) are factored directly onto the canonical
`LeftPreLieAlgebra.IsLeftPreLieModule` class from
`PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieModule`.

## Main declarations

- `LinearMap.IsLeftSymmetricRep`, `LeftPreLieAlgebra.IsRepresentation`: representations `(ρ, μ)` of
  an `R`-bilinear multiplication `mul` and of a Mathlib `LeftPreLieAlgebra R A` (factored onto
  `LeftPreLieAlgebra.IsLeftPreLieModule`).
- `LinearMap.IsLeftSymmetric.isLeftSymmetricRep_regular`,
  `LeftPreLieAlgebra.isRepresentation_regular`, `LinearMap.isLeftSymmetricRep_zero`,
  `LeftPreLieAlgebra.isRepresentation_mulLeftLieHom_zero`: regular, zero, and left-action
  representations.
- `LinearMap.IsLeftSymmetricRep.sub_map_commBracket`,
  `LeftPreLieAlgebra.IsRepresentation.subLieHom`, `LinearEquiv.conjBilin`,
  `LinearEquiv.conjEndHom`, `LinearEquiv.isLeftSymmetricRep_conj_iff`: sub-adjacent Lie algebra
  representation `ρ - μ` and linear-equivalence transfer.
- `LinearMap.preLieSemidirectBilin`, `LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff`,
  `LeftPreLieAlgebra.Semidirect`: semidirect product bilinear multiplication, exact equivalence
  with left-symmetry and representation axioms, and bundled `LeftPreLieAlgebra` type wrapper.
- `LinearMap.IsBilinNijenhuis`, `LinearMap.isBilinNijenhuis_add_smul_id_iff`,
  `LinearMap.isBilinNijenhuis_forall_linear_comb_iff`: Nijenhuis operators on general `R`-bilinear
  multiplications, scalar/affine closure, and linear-pencil characterization.
- `LinearMap.nijenhuisBilin`, `LinearMap.IsBilinNijenhuis.map_nijenhuisBilin`,
  `LinearMap.IsBilinNijenhuis.mulAssociator_nijenhuisBilin`,
  `LinearMap.IsBilinNijenhuis.isLeftSymmetric_nijenhuisBilin`,
  `LeftPreLieAlgebra.isLeftSymmetric_nijenhuisBilin`, `LeftPreLieAlgebra.nijenhuisHom`: deformed
  Nijenhuis multiplication, associator expansion, preservation of left-symmetry, and algebra
  homomorphism property.
- `LinearMap.nonScalarPreLieNijenhuis`, `LinearMap.nonPreLieNijenhuis`,
  `LinearMap.not_isLeftSymmetricRep_self_nonAssocLeftSymmMul`: characteristic-free separation
  witnesses over any nontrivial commutative ring `R`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Bilinear and Typeclass Pre-Lie Representations -/

namespace LinearMap
section Representation
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- A pair of `R`-linear maps `ρ, μ : g →ₗ[R] Module.End R V` is a representation of an
`R`-bilinear multiplication `mul : g →ₗ[R] g →ₗ[R] g` on `V` if `ρ` preserves the commutator
bracket `commBracket mul` and `(ρ, μ)` satisfies the right pre-Lie bimodule identity
`μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y`. -/
@[expose] def IsLeftSymmetricRep (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    Prop :=
  (∀ x y : g, ρ (commBracket mul x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
    (∀ x y : g, μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y)

/-- Definitional unfolding of `LinearMap.IsLeftSymmetricRep`. -/
theorem isLeftSymmetricRep_def (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    IsLeftSymmetricRep mul ρ μ ↔
      (∀ x y : g, ρ (commBracket mul x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
        (∀ x y : g, μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y) := Iff.rfl

/-- Characterization of `LinearMap.IsLeftSymmetricRep`. -/
@[grind =]
theorem isLeftSymmetricRep_iff {mul : g →ₗ[R] g →ₗ[R] g} {ρ μ : g →ₗ[R] Module.End R V} :
    IsLeftSymmetricRep mul ρ μ ↔
      (∀ x y : g, ρ (commBracket mul x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
        (∀ x y : g, μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y) := Iff.rfl

/-- Left-action commutator homomorphism law for `LinearMap.IsLeftSymmetricRep`. -/
theorem IsLeftSymmetricRep.map_commBracket {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) :
    ρ (commBracket mul x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x := h.1 x y

/-- Pointwise left-action commutator identity `ρ [x, y] v = ρ x (ρ y v) - ρ y (ρ x v)`. -/
theorem IsLeftSymmetricRep.map_commBracket_apply {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) (v : V) :
    ρ (commBracket mul x y) v = ρ x (ρ y v) - ρ y (ρ x v) :=
  DFunLike.congr_fun (h.map_commBracket x y) v

/-- Right-action operator identity `μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y`. -/
theorem IsLeftSymmetricRep.mu_comp_mu {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) :
    μ y ∘ₗ μ x - μ (mul x y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y := h.2 x y

/-- Pointwise right-action identity `μ y (μ x v) - μ (mul x y) v = μ y (ρ x v) - ρ x (μ y v)`. -/
theorem IsLeftSymmetricRep.mu_comp_mu_apply {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) (v : V) :
    μ y (μ x v) - μ (mul x y) v = μ y (ρ x v) - ρ x (μ y v) :=
  DFunLike.congr_fun (h.mu_comp_mu x y) v

/-- Solved form of the right-action law: `μ (mul x y) = μ y ∘ₗ μ x - μ y ∘ₗ ρ x + ρ x ∘ₗ μ y`. -/
theorem IsLeftSymmetricRep.mu_mul_eq {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) :
    μ (mul x y) = μ y ∘ₗ μ x - μ y ∘ₗ ρ x + ρ x ∘ₗ μ y := by
  have hmu := h.mu_comp_mu x y
  calc
    μ (mul x y) = μ y ∘ₗ μ x - (μ y ∘ₗ μ x - μ (mul x y)) := by abel
    _ = μ y ∘ₗ μ x - μ y ∘ₗ ρ x + ρ x ∘ₗ μ y := by rw [hmu]; abel

/-- Pointwise solved form `μ (mul x y) v = μ y (μ x v) - μ y (ρ x v) + ρ x (μ y v)`. -/
theorem IsLeftSymmetricRep.mu_mul_apply {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) (v : V) :
    μ (mul x y) v = μ y (μ x v) - μ y (ρ x v) + ρ x (μ y v) :=
  DFunLike.congr_fun (h.mu_mul_eq x y) v

/-- The trivial pair `(0, 0)` is a representation of every `R`-bilinear multiplication `mul`. -/
theorem isLeftSymmetricRep_zero (mul : g →ₗ[R] g →ₗ[R] g) :
    IsLeftSymmetricRep mul (0 : g →ₗ[R] Module.End R V) 0 := by
  rw [isLeftSymmetricRep_iff]; simp

/-- A pair `(ρ, 0)` with vanishing right action is a pre-Lie representation if and only if `ρ`
preserves the commutator bracket. -/
theorem isLeftSymmetricRep_zero_right_iff {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ : g →ₗ[R] Module.End R V} :
    IsLeftSymmetricRep mul ρ 0 ↔ ∀ x y : g, ρ (commBracket mul x y) = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x := by
  rw [isLeftSymmetricRep_iff]; simp

/-- Sub-adjacent Lie representation: for any pre-Lie representation `(ρ, μ)` of `mul`, the
difference `ρ - μ` intertwines `commBracket mul` with the commutator of endomorphisms. -/
theorem IsLeftSymmetricRep.sub_map_commBracket {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (h : IsLeftSymmetricRep mul ρ μ) (x y : g) :
    (ρ - μ) (commBracket mul x y) = (ρ - μ) x ∘ₗ (ρ - μ) y - (ρ - μ) y ∘ₗ (ρ - μ) x := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, h.map_commBracket x y,
    commBracket_apply, map_sub, h.mu_mul_eq x y, h.mu_mul_eq y x]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp]; abel
end Representation
end LinearMap

namespace LeftPreLieAlgebra
section TypeclassRepresentation
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A V : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup V] [Module R V]

/-- Equivalence between `LeftPreLieAlgebra.IsLeftPreLieModule` and
`LinearMap.IsLeftSymmetricRep (LinearMap.mul R A)`. -/
theorem isLeftPreLieModule_iff_isLeftSymmetricRep (ρ μ : A →ₗ[R] Module.End R V) :
    IsLeftPreLieModule ρ μ ↔ LinearMap.IsLeftSymmetricRep (LinearMap.mul R A) ρ μ := by
  rw [isLeftPreLieModule_iff, LinearMap.isLeftSymmetricRep_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · ext v
    have hv := LinearMap.congr_fun (h₁ x y) v
    simpa only [LinearMap.commBracket_mul_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply] using hv
  · ext v
    have hv := LinearMap.congr_fun (h₂ x y) v
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.comp_apply] at hv
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mul_apply']
    grind
  · ext v
    have hv := LinearMap.congr_fun (h₁ x y) v
    simpa only [LinearMap.commBracket_mul_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply] using hv
  · ext v
    have hv := LinearMap.congr_fun (h₂ x y) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mul_apply'] at hv
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.comp_apply]
    grind

/-- A representation `(ρ, μ)` of a Mathlib `LeftPreLieAlgebra R A` on an `R`-module `V`, factored
directly onto `LeftPreLieAlgebra.IsLeftPreLieModule`. -/
@[expose] def IsRepresentation (ρ μ : A →ₗ[R] Module.End R V) : Prop :=
  IsLeftPreLieModule ρ μ

/-- Equivalence characterizing `LeftPreLieAlgebra.IsRepresentation` in terms of
`LinearMap.IsLeftSymmetricRep`. -/
theorem isRepresentation_def (ρ μ : A →ₗ[R] Module.End R V) :
    IsRepresentation ρ μ ↔ LinearMap.IsLeftSymmetricRep (LinearMap.mul R A) ρ μ :=
  isLeftPreLieModule_iff_isLeftSymmetricRep ρ μ

/-- Characterization of `LeftPreLieAlgebra.IsRepresentation`. -/
@[grind =] theorem isRepresentation_iff {ρ μ : A →ₗ[R] Module.End R V} :
    IsRepresentation ρ μ ↔
      (∀ x y : A, ρ ⁅x, y⁆ = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x) ∧
        (∀ x y : A, μ y ∘ₗ μ x - μ (x * y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y) := by
  rw [isRepresentation_def, LinearMap.isLeftSymmetricRep_iff]
  simp only [LinearMap.commBracket_mul_apply, LinearMap.mul_apply']

/-- Viewing `LeftPreLieAlgebra.IsRepresentation` as `LinearMap.IsLeftSymmetricRep`. -/
theorem IsRepresentation.isLeftSymmetricRep {ρ μ : A →ₗ[R] Module.End R V}
    (h : IsRepresentation ρ μ) : LinearMap.IsLeftSymmetricRep (LinearMap.mul R A) ρ μ :=
  (isRepresentation_def ρ μ).mp h

/-- Left-action Lie bracket law `ρ ⁅x, y⁆ = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x` for a representation. -/
theorem IsRepresentation.map_lie {ρ μ : A →ₗ[R] Module.End R V} (h : IsRepresentation ρ μ)
    (x y : A) : ρ ⁅x, y⁆ = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x := by
  ext v
  have hv := LinearMap.congr_fun
    (@IsLeftPreLieModule.map_lie_theta _ _ _ _ _ _ _ _ ρ μ h x y) v
  simpa only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.comp_apply] using hv

/-- Right-action operator law `μ y ∘ₗ μ x - μ (x * y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y`. -/
theorem IsRepresentation.mu_comp_mu {ρ μ : A →ₗ[R] Module.End R V} (h : IsRepresentation ρ μ)
    (x y : A) : μ y ∘ₗ μ x - μ (x * y) = μ y ∘ₗ ρ x - ρ x ∘ₗ μ y :=
  h.isLeftSymmetricRep.mu_comp_mu x y

/-- Solved form `μ (x * y) = μ y ∘ₗ μ x - μ y ∘ₗ ρ x + ρ x ∘ₗ μ y` for a representation. -/
theorem IsRepresentation.mu_mul_eq {ρ μ : A →ₗ[R] Module.End R V} (h : IsRepresentation ρ μ)
    (x y : A) : μ (x * y) = μ y ∘ₗ μ x - μ y ∘ₗ ρ x + ρ x ∘ₗ μ y :=
  h.isLeftSymmetricRep.mu_mul_eq x y

/-- Regular representation `(LinearMap.mul R A, (LinearMap.mul R A).flip)` of a left pre-Lie
`R`-algebra `A` on itself, inherited from `isLeftPreLieModule_adjoint`. -/
theorem isRepresentation_regular :
    IsRepresentation (LinearMap.mul R A) (LinearMap.mul R A).flip :=
  isLeftPreLieModule_adjoint

/-- Zero representation `(0, 0)` of a left pre-Lie `R`-algebra `A` on any `R`-module `V`,
inherited from `isLeftPreLieModule_trivial`. -/
theorem isRepresentation_zero : IsRepresentation (0 : A →ₗ[R] Module.End R V) 0 :=
  isLeftPreLieModule_trivial

/-- Left multiplication `(mulLeftLieHom R A, 0)` with zero right action forms a representation of
`A` on itself. -/
theorem isRepresentation_mulLeftLieHom_zero :
    IsRepresentation (mulLeftLieHom R A).toLinearMap 0 := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ by simp⟩
  ext z
  have hl := DFunLike.congr_fun ((mulLeftLieHom R A).map_lie (x := x) (y := y)) z
  simpa only [LieHom.coe_toLinearMap, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply] using hl

/-- Bundled Lie algebra homomorphism `ρ - μ : A →ₗ⁅R⁆ Module.End R V` from the sub-adjacent Lie
algebra of `A` induced by a pre-Lie representation `(ρ, μ)`, defined via
`IsLeftPreLieModule.diffLieHom`. -/
@[expose] def IsRepresentation.subLieHom {ρ μ : A →ₗ[R] Module.End R V}
    (h : IsRepresentation ρ μ) : A →ₗ⁅R⁆ Module.End R V :=
  @IsLeftPreLieModule.diffLieHom _ _ _ _ _ _ _ _ ρ μ h

/-- Definitional unfolding of `LeftPreLieAlgebra.IsRepresentation.subLieHom`. -/
theorem IsRepresentation.subLieHom_def {ρ μ : A →ₗ[R] Module.End R V}
    (h : IsRepresentation ρ μ) : (h.subLieHom : A →ₗ[R] Module.End R V) = ρ - μ := by
  ext x v
  exact LinearMap.congr_fun
    (@IsLeftPreLieModule.diffLieHom_apply _ _ _ _ _ _ _ _ ρ μ h x) v

@[simp, grind =] theorem IsRepresentation.subLieHom_apply {ρ μ : A →ₗ[R] Module.End R V}
    (h : IsRepresentation ρ μ) (x : A) : h.subLieHom x = ρ x - μ x :=
  @IsLeftPreLieModule.diffLieHom_apply _ _ _ _ _ _ _ _ ρ μ h x

/-- On the regular representation, `subLieHom` recovers the adjoint representation
`LieAlgebra.ad R A` of the sub-adjacent Lie algebra. -/
theorem subLieHom_regular_eq_ad :
    (isRepresentation_regular (R := R) (A := A)).subLieHom = LieAlgebra.ad R A := by
  ext x y; simp [Ring.lie_def]
end TypeclassRepresentation
end LeftPreLieAlgebra

namespace LinearEquiv
section Transfer
variable {R g g' V V' : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup g'] [Module R g'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

/-- Pushforward of an `R`-bilinear multiplication `mul : g →ₗ[R] g →ₗ[R] g` along an `R`-linear
equivalence `e₁ : g ≃ₗ[R] g'`. -/
@[expose] def conjBilin (e₁ : g ≃ₗ[R] g') (mul : g →ₗ[R] g →ₗ[R] g) :
    g' →ₗ[R] g' →ₗ[R] g' :=
  LinearMap.mk₂ R (fun x' y' ↦ e₁ (mul (e₁.symm x') (e₁.symm y')))
    (fun x₁ x₂ y ↦ by simp)
    (fun r x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp)
    (fun r x y ↦ by simp)

/-- Definitional unfolding of `LinearEquiv.conjBilin`. -/
theorem conjBilin_def (e₁ : g ≃ₗ[R] g') (mul : g →ₗ[R] g →ₗ[R] g) :
    e₁.conjBilin mul = LinearMap.mk₂ R (fun x' y' ↦ e₁ (mul (e₁.symm x') (e₁.symm y')))
      (fun x₁ x₂ y ↦ by simp)
      (fun r x y ↦ by simp)
      (fun x y₁ y₂ ↦ by simp)
      (fun r x y ↦ by simp) := rfl

@[simp, grind =] theorem conjBilin_apply (e₁ : g ≃ₗ[R] g') (mul : g →ₗ[R] g →ₗ[R] g) (x' y' : g') :
    e₁.conjBilin mul x' y' = e₁ (mul (e₁.symm x') (e₁.symm y')) := rfl

@[simp] theorem conjBilin_refl (mul : g →ₗ[R] g →ₗ[R] g) :
    (LinearEquiv.refl R g).conjBilin mul = mul := by ext x y; simp

@[simp] theorem conjBilin_symm_conjBilin (e₁ : g ≃ₗ[R] g') (mul : g →ₗ[R] g →ₗ[R] g) :
    e₁.symm.conjBilin (e₁.conjBilin mul) = mul := by ext x y; simp

/-- Commutator bracket of `e₁.conjBilin mul` equals `e₁.conjBilin (commBracket mul)`. -/
theorem commBracket_conjBilin_apply (e₁ : g ≃ₗ[R] g') (mul : g →ₗ[R] g →ₗ[R] g) (x' y' : g') :
    LinearMap.commBracket (e₁.conjBilin mul) x' y' =
      e₁ (LinearMap.commBracket mul (e₁.symm x') (e₁.symm y')) := by
  simp [LinearMap.commBracket_apply]

/-- Transport along `e₁ : g ≃ₗ[R] g'` preserves and reflects `LinearMap.IsLeftSymmetric`. -/
theorem isLeftSymmetric_conjBilin_iff (e₁ : g ≃ₗ[R] g') {mul : g →ₗ[R] g →ₗ[R] g} :
    LinearMap.IsLeftSymmetric (e₁.conjBilin mul) ↔ LinearMap.IsLeftSymmetric mul := by
  refine ⟨fun h x y z ↦ ?_, fun h x' y' z' ↦ ?_⟩
  · have h' := h (e₁ x) (e₁ y) (e₁ z)
    simp only [LinearMap.mulAssociator_apply, conjBilin_apply, symm_apply_apply,
      ← map_sub] at h'
    exact e₁.injective h'
  · simp only [LinearMap.mulAssociator_apply, conjBilin_apply, symm_apply_apply, ← map_sub]
    exact congrArg e₁ (h (e₁.symm x') (e₁.symm y') (e₁.symm z'))

/-- Pushforward of an operator family `ρ : g →ₗ[R] Module.End R V` along `e₁ : g ≃ₗ[R] g'` and
`e₂ : V ≃ₗ[R] V'`, sending `x' ↦ e₂.conj (ρ (e₁.symm x'))`. -/
@[expose] def conjEndHom (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V') (ρ : g →ₗ[R] Module.End R V) :
    g' →ₗ[R] Module.End R V' :=
  (e₂.conj : Module.End R V ≃ₗ[R] Module.End R V').toLinearMap ∘ₗ ρ ∘ₗ e₁.symm.toLinearMap

/-- Definitional unfolding of `LinearEquiv.conjEndHom`. -/
theorem conjEndHom_def (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V') (ρ : g →ₗ[R] Module.End R V) :
    e₁.conjEndHom e₂ ρ =
      (e₂.conj : Module.End R V ≃ₗ[R] Module.End R V').toLinearMap ∘ₗ ρ ∘ₗ e₁.symm.toLinearMap :=
  rfl

@[simp, grind =] theorem conjEndHom_apply_apply (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V')
    (ρ : g →ₗ[R] Module.End R V) (x' : g') (v' : V') :
    e₁.conjEndHom e₂ ρ x' v' = e₂ (ρ (e₁.symm x') (e₂.symm v')) := rfl

@[simp] theorem conjEndHom_symm (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V') (ρ : g →ₗ[R] Module.End R V) :
    e₁.symm.conjEndHom e₂.symm (e₁.conjEndHom e₂ ρ) = ρ := by ext x v; simp

private lemma isLeftSymmetricRep_conj_of (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V')
    {mul : g →ₗ[R] g →ₗ[R] g} {ρ μ : g →ₗ[R] Module.End R V}
    (h : LinearMap.IsLeftSymmetricRep mul ρ μ) :
    LinearMap.IsLeftSymmetricRep (e₁.conjBilin mul) (e₁.conjEndHom e₂ ρ)
      (e₁.conjEndHom e₂ μ) := by
  rw [LinearMap.isLeftSymmetricRep_def]
  refine ⟨fun x' y' ↦ ?_, fun x' y' ↦ ?_⟩
  · ext v'
    have h₁ := h.map_commBracket_apply (e₁.symm x') (e₁.symm y') (e₂.symm v')
    simp only [commBracket_conjBilin_apply, conjEndHom_apply_apply, symm_apply_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, ← map_sub, h₁]
  · ext v'
    have h₂ := h.mu_comp_mu_apply (e₁.symm x') (e₁.symm y') (e₂.symm v')
    simp only [conjBilin_apply, conjEndHom_apply_apply, symm_apply_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, ← map_sub, h₂]

/-- Linear equivalence transfer: `(e₁.conjEndHom e₂ ρ, e₁.conjEndHom e₂ μ)` is a representation of
`e₁.conjBilin mul` if and only if `(ρ, μ)` is a representation of `mul`. -/
theorem isLeftSymmetricRep_conj_iff (e₁ : g ≃ₗ[R] g') (e₂ : V ≃ₗ[R] V')
    {mul : g →ₗ[R] g →ₗ[R] g} {ρ μ : g →ₗ[R] Module.End R V} :
    LinearMap.IsLeftSymmetricRep (e₁.conjBilin mul) (e₁.conjEndHom e₂ ρ) (e₁.conjEndHom e₂ μ) ↔
      LinearMap.IsLeftSymmetricRep mul ρ μ := by
  refine ⟨fun h ↦ ?_, isLeftSymmetricRep_conj_of e₁ e₂⟩
  have h' := isLeftSymmetricRep_conj_of e₁.symm e₂.symm h
  simpa only [conjBilin_symm_conjBilin, conjEndHom_symm] using h'
end Transfer
end LinearEquiv

namespace LinearMap
section Regular
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- Regular representation: for any left-symmetric `R`-bilinear multiplication `mul`, its left
and right multiplication maps `(mul, mul.flip)` form a representation of `mul` on `g`, derived
from `LeftPreLieAlgebra.isLeftPreLieModule_adjoint` on `BilinAlg mul`. -/
theorem IsLeftSymmetric.isLeftSymmetricRep_regular {mul : g →ₗ[R] g →ₗ[R] g}
    (h : IsLeftSymmetric mul) : IsLeftSymmetricRep mul mul mul.flip := by
  let instRing := BilinAlg.leftPreLieRing h
  let instAlg := BilinAlg.leftPreLieAlgebra (R := R) h
  have hadj := (@LeftPreLieAlgebra.isLeftPreLieModule_iff_isLeftSymmetricRep R (BilinAlg mul)
    (BilinAlg mul) _ instRing instAlg _ _
    (@LinearMap.mul R (BilinAlg mul) _ _ _ _ _)
    (@LinearMap.mul R (BilinAlg mul) _ _ _ _ _).flip).mp
    (@LeftPreLieAlgebra.isLeftPreLieModule_adjoint R (BilinAlg mul) _ instRing instAlg)
  have hconj := (LinearEquiv.isLeftSymmetricRep_conj_iff
    (ofBilinAlg mul) (ofBilinAlg mul)).mpr hadj
  have hmul : (ofBilinAlg mul).conjBilin (@LinearMap.mul R (BilinAlg mul) _ _ _ _ _) = mul := by
    ext x y; rfl
  have hleft : (ofBilinAlg mul).conjEndHom (ofBilinAlg mul)
      (@LinearMap.mul R (BilinAlg mul) _ _ _ _ _) = mul := by
    ext x y; rfl
  have hright : (ofBilinAlg mul).conjEndHom (ofBilinAlg mul)
      (@LinearMap.mul R (BilinAlg mul) _ _ _ _ _).flip = mul.flip := by
    ext x y; rfl
  rwa [hmul, hleft, hright] at hconj
end Regular
end LinearMap

/-! ### 2. Semidirect Product of a Pre-Lie Algebra and a Representation -/

namespace LinearMap
section SemidirectBilin
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- Semidirect product `R`-bilinear multiplication on `g × V` given by
`(x, u) · (y, v) = (mul x y, ρ x v + μ y u)`. -/
@[expose] def preLieSemidirectBilin (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  LinearMap.mk₂ R (fun p q ↦ (mul p.1 q.1, ρ p.1 q.2 + μ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp; abel)
    (fun r p q ↦ by ext <;> simp [smul_add])
    (fun p q₁ q₂ ↦ by ext <;> simp; abel)
    (fun r p q ↦ by ext <;> simp [smul_add])

/-- Definitional unfolding of `LinearMap.preLieSemidirectBilin`. -/
theorem preLieSemidirectBilin_def (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    preLieSemidirectBilin mul ρ μ =
      LinearMap.mk₂ R (fun p q ↦ (mul p.1 q.1, ρ p.1 q.2 + μ q.1 p.2))
        (fun p₁ p₂ q ↦ by ext <;> simp; abel)
        (fun r p q ↦ by ext <;> simp [smul_add])
        (fun p q₁ q₂ ↦ by ext <;> simp; abel)
        (fun r p q ↦ by ext <;> simp [smul_add]) := rfl

@[simp, grind =]
theorem preLieSemidirectBilin_apply (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (p q : g × V) :
    preLieSemidirectBilin mul ρ μ p q = (mul p.1 q.1, ρ p.1 q.2 + μ q.1 p.2) := rfl

/-- First projection of `LinearMap.preLieSemidirectBilin`. -/
@[grind =]
theorem fst_preLieSemidirectBilin (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (p q : g × V) : (preLieSemidirectBilin mul ρ μ p q).1 = mul p.1 q.1 := rfl

/-- Second projection of `LinearMap.preLieSemidirectBilin`. -/
@[grind =]
theorem snd_preLieSemidirectBilin (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (p q : g × V) : (preLieSemidirectBilin mul ρ μ p q).2 = ρ p.1 q.2 + μ q.1 p.2 := rfl

/-- Commutator bracket of `preLieSemidirectBilin mul ρ μ`: its second component is the Lie
semidirect product action `(ρ - μ) p.1 q.2 - (ρ - μ) q.1 p.2`. -/
theorem commBracket_preLieSemidirectBilin_apply (mul : g →ₗ[R] g →ₗ[R] g)
    (ρ μ : g →ₗ[R] Module.End R V) (p q : g × V) :
    commBracket (preLieSemidirectBilin mul ρ μ) p q =
      (commBracket mul p.1 q.1, (ρ - μ) p.1 q.2 - (ρ - μ) q.1 p.2) := by
  ext <;> simp only [commBracket_apply, preLieSemidirectBilin_apply, Prod.fst_sub, Prod.snd_sub,
    LinearMap.sub_apply]
  abel

/-- **Semidirect product characterization**: `preLieSemidirectBilin mul ρ μ` on `g × V` is
left-symmetric if and only if `mul` is left-symmetric on `g` and `(ρ, μ)` is a representation of
`mul` on `V`. -/
theorem isLeftSymmetric_preLieSemidirectBilin_iff {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} :
    IsLeftSymmetric (preLieSemidirectBilin mul ρ μ) ↔
      IsLeftSymmetric mul ∧ IsLeftSymmetricRep mul ρ μ := by
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_, ?_⟩, fun ⟨hmul, hrep⟩ p q r ↦ ?_⟩
  · have h₁ := congrArg Prod.fst (h (x, 0) (y, 0) (z, 0))
    simpa only [mulAssociator_apply, preLieSemidirectBilin_apply, Prod.fst_sub] using h₁
  · rw [isLeftSymmetricRep_def]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · ext w
      have hw := congrArg Prod.snd (h (x, 0) (y, 0) (0, w))
      simp only [mulAssociator_apply, preLieSemidirectBilin_apply, Prod.snd_sub, map_zero,
        add_zero] at hw
      simp only [commBracket_apply, map_sub, LinearMap.sub_apply, LinearMap.comp_apply]
      exact eq_of_sub_eq_zero (by
        calc
          ρ (mul x y) w - ρ (mul y x) w - (ρ x (ρ y w) - ρ y (ρ x w))
            = (ρ (mul x y) w - ρ x (ρ y w)) - (ρ (mul y x) w - ρ y (ρ x w)) := by abel
          _ = 0 := sub_eq_zero.mpr hw)
    · ext v
      have hv := congrArg Prod.snd (h (0, v) (x, 0) (y, 0))
      simp only [mulAssociator_apply, preLieSemidirectBilin_apply, Prod.snd_sub, map_zero,
        LinearMap.zero_apply, add_zero, zero_add] at hv
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]; exact hv
  · ext
    · simpa only [mulAssociator_apply, preLieSemidirectBilin_apply, Prod.fst_sub] using
        hmul p.1 q.1 r.1
    · have hρ := hrep.map_commBracket_apply p.1 q.1 r.2
      have hμ₁ := hrep.mu_mul_apply p.1 r.1 q.2
      have hμ₂ := hrep.mu_mul_apply q.1 r.1 p.2
      simp only [commBracket_apply, map_sub] at hρ
      simp only [mulAssociator_apply, preLieSemidirectBilin_apply, Prod.snd_sub, map_add]
      rw [hμ₁, hμ₂]
      exact eq_of_sub_eq_zero (by
        calc
          ρ (mul p.1 q.1) r.2 + (μ r.1 (ρ p.1 q.2) + μ r.1 (μ q.1 p.2)) -
              (ρ p.1 (ρ q.1 r.2) + ρ p.1 (μ r.1 q.2) +
                (μ r.1 (μ q.1 p.2) - μ r.1 (ρ q.1 p.2) + ρ q.1 (μ r.1 p.2))) -
              (ρ (mul q.1 p.1) r.2 + (μ r.1 (ρ q.1 p.2) + μ r.1 (μ p.1 q.2)) -
                (ρ q.1 (ρ p.1 r.2) + ρ q.1 (μ r.1 p.2) +
                  (μ r.1 (μ p.1 q.2) - μ r.1 (ρ p.1 q.2) + ρ p.1 (μ r.1 q.2))))
            = (ρ (mul p.1 q.1) r.2 - ρ (mul q.1 p.1) r.2) -
                (ρ p.1 (ρ q.1 r.2) - ρ q.1 (ρ p.1 r.2)) := by abel
          _ = 0 := sub_eq_zero.mpr hρ)
end SemidirectBilin
end LinearMap

namespace LeftPreLieAlgebra
section SemidirectType
variable {R A V : Type*} [CommRing R]

/-- Bundled semidirect product carrier `A ⋉_{(ρ, μ)} V` equipped with multiplication
`(x, u) * (y, v) = (x * y, ρ x v + μ y u)`. -/
@[ext]
structure Semidirect [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup V] [Module R V]
    (ρ μ : A →ₗ[R] Module.End R V) where
  /-- Base algebra component in `A`. -/
  fst : A
  /-- Representation fiber component in `V`. -/
  snd : V

namespace Semidirect
section RingInstances
variable [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup V] [Module R V]
variable {ρ μ : A →ₗ[R] Module.End R V}
instance : Zero (Semidirect ρ μ) := ⟨⟨0, 0⟩⟩

instance : Inhabited (Semidirect ρ μ) := ⟨0⟩

instance : Add (Semidirect ρ μ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance : Neg (Semidirect ρ μ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance : Sub (Semidirect ρ μ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance : SMul ℕ (Semidirect ρ μ) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

instance : SMul ℤ (Semidirect ρ μ) := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩

instance : SMul R (Semidirect ρ μ) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

instance : Mul (Semidirect ρ μ) := ⟨fun x y ↦ ⟨x.fst * y.fst, ρ x.fst y.snd + μ y.fst x.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : Semidirect ρ μ).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : Semidirect ρ μ).snd = 0 := rfl

@[simp, grind =] theorem add_fst (x y : Semidirect ρ μ) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd (x y : Semidirect ρ μ) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (x : Semidirect ρ μ) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd (x : Semidirect ρ μ) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst (x y : Semidirect ρ μ) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd (x y : Semidirect ρ μ) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem nsmul_fst (n : ℕ) (x : Semidirect ρ μ) : (n • x).fst = n • x.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (x : Semidirect ρ μ) : (n • x).snd = n • x.snd := rfl

@[simp] theorem zsmul_fst (z : ℤ) (x : Semidirect ρ μ) : (z • x).fst = z • x.fst := rfl

@[simp] theorem zsmul_snd (z : ℤ) (x : Semidirect ρ μ) : (z • x).snd = z • x.snd := rfl

@[simp, grind =] theorem smul_fst (r : R) (x : Semidirect ρ μ) : (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem smul_snd (r : R) (x : Semidirect ρ μ) : (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem mul_fst (x y : Semidirect ρ μ) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem mul_snd (x y : Semidirect ρ μ) :
    (x * y).snd = ρ x.fst y.snd + μ y.fst x.snd := rfl

instance instAddCommGroup : AddCommGroup (Semidirect ρ μ) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_smul]
  zsmul_neg' n x := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

instance instModule : Module R (Semidirect ρ μ) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (Semidirect ρ μ) where
  left_distrib x y z := by ext <;> simp [left_distrib]; abel
  right_distrib x y z := by ext <;> simp [right_distrib]; abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (Semidirect ρ μ) (Semidirect ρ μ) :=
  ⟨fun r x y ↦ by ext <;> simp [smul_mul_assoc, smul_add]⟩

instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (Semidirect ρ μ) (Semidirect ρ μ) :=
  ⟨fun r x y ↦ by ext <;> simp [mul_smul_comm, smul_add]⟩

variable (ρ μ) in
/-- Canonical `R`-linear equivalence `Semidirect ρ μ ≃ₗ[R] A × V`. -/
@[expose] def toProd : Semidirect ρ μ ≃ₗ[R] A × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProd_apply (x : Semidirect ρ μ) : toProd ρ μ x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem toProd_symm_apply (p : A × V) : (toProd ρ μ).symm p = ⟨p.1, p.2⟩ := rfl

variable (ρ μ) in
/-- Canonical non-unital `R`-algebra projection `Semidirect ρ μ →ₙₐ[R] A`. -/
@[expose] def fstHom : Semidirect ρ μ →ₙₐ[R] A where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem fstHom_apply (x : Semidirect ρ μ) : fstHom ρ μ x = x.fst := rfl

variable (ρ μ) in
/-- Canonical `R`-linear inclusion `V →ₗ[R] Semidirect ρ μ` as an abelian fiber ideal. -/
@[expose] def inr : V →ₗ[R] Semidirect ρ μ where
  toFun v := ⟨0, v⟩
  map_add' v₁ v₂ := by ext <;> simp
  map_smul' r v := by ext <;> simp

@[simp, grind =] theorem inr_fst (v : V) : (inr ρ μ v).fst = 0 := rfl

@[simp, grind =] theorem inr_snd (v : V) : (inr ρ μ v).snd = v := rfl

@[simp] theorem inr_mul_inr (u v : V) : inr ρ μ u * inr ρ μ v = 0 := by ext <;> simp
end RingInstances

section PreLieInstances
variable [LeftPreLieRing A] [LeftPreLieAlgebra R A] [AddCommGroup V] [Module R V]
variable {ρ μ : A →ₗ[R] Module.End R V}

/-- When `(ρ, μ)` is a representation of `LeftPreLieAlgebra R A`, `Semidirect ρ μ` is a
`LeftPreLieRing`. -/
instance instLeftPreLieRing [h : Fact (IsRepresentation ρ μ)] :
    LeftPreLieRing (Semidirect ρ μ) where
  assoc_symm' x y z := by
    have hls := (LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff (mul := LinearMap.mul R A)
      (ρ := ρ) (μ := μ)).mpr ⟨LeftPreLieAlgebra.isLeftSymmetric_mul, h.out.isLeftSymmetricRep⟩
    have hxyz := hls (x.fst, x.snd) (y.fst, y.snd) (z.fst, z.snd)
    simp only [LinearMap.mulAssociator_apply, LinearMap.preLieSemidirectBilin_apply,
      LinearMap.mul_apply'] at hxyz
    ext
    · simpa only [associator_apply, sub_fst, mul_fst, Prod.fst_sub] using congrArg Prod.fst hxyz
    · simpa only [associator_apply, sub_snd, mul_snd, mul_fst, Prod.snd_sub] using
        congrArg Prod.snd hxyz

/-- When `(ρ, μ)` is a representation of `LeftPreLieAlgebra R A`, `Semidirect ρ μ` is a
`LeftPreLieAlgebra R`. -/
instance instLeftPreLieAlgebra [Fact (IsRepresentation ρ μ)] :
    LeftPreLieAlgebra R (Semidirect ρ μ) where

@[simp, grind =] theorem lie_fst [Fact (IsRepresentation ρ μ)] (x y : Semidirect ρ μ) :
    ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl

@[simp, grind =] theorem lie_snd [Fact (IsRepresentation ρ μ)] (x y : Semidirect ρ μ) :
    ⁅x, y⁆.snd = ρ x.fst y.snd + μ y.fst x.snd - (ρ y.fst x.snd + μ x.fst y.snd) := rfl
end PreLieInstances
end Semidirect

/-- Canonical `Fact` instance witnessing `isRepresentation_regular` on any `LeftPreLieAlgebra`,
making `Semidirect (LinearMap.mul R A) (LinearMap.mul R A).flip` a `LeftPreLieAlgebra R`
unconditionally. -/
instance instFactIsRepresentationRegular [LeftPreLieRing A] [LeftPreLieAlgebra R A] :
    Fact (IsRepresentation (LinearMap.mul R A) (LinearMap.mul R A).flip) :=
  ⟨isRepresentation_regular⟩

/-- Canonical `Fact` instance witnessing `isRepresentation_zero` on any `LeftPreLieAlgebra`. -/
instance instFactIsRepresentationZero [LeftPreLieRing A] [LeftPreLieAlgebra R A]
    [AddCommGroup V] [Module R V] :
    Fact (IsRepresentation (0 : A →ₗ[R] Module.End R V) 0) :=
  ⟨isRepresentation_zero⟩
end SemidirectType
end LeftPreLieAlgebra

/-! ### 3. Bilinear and Pre-Lie Nijenhuis Operators and Deformed Left-Symmetric Multiplication -/

namespace LinearMap
section BilinNijenhuis
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- An `R`-linear endomorphism `N : Module.End R g` is a Nijenhuis operator for an `R`-bilinear
multiplication `mul : g →ₗ[R] g →ₗ[R] g` if
`mul (N x) (N y) = N (mul (N x) y + mul x (N y) - N (mul x y))` for all `x, y : g`. -/
@[expose] def IsBilinNijenhuis (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) : Prop :=
  ∀ x y : g, mul (N x) (N y) = N (mul (N x) y + mul x (N y) - N (mul x y))

/-- Definitional unfolding of `LinearMap.IsBilinNijenhuis`. -/
theorem isBilinNijenhuis_def (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    IsBilinNijenhuis mul N ↔
      ∀ x y : g, mul (N x) (N y) = N (mul (N x) y + mul x (N y) - N (mul x y)) := Iff.rfl

/-- Characterization of `LinearMap.IsBilinNijenhuis`. -/
@[grind =] theorem isBilinNijenhuis_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} :
    IsBilinNijenhuis mul N ↔
      ∀ x y : g, mul (N x) (N y) = N (mul (N x) y + mul x (N y) - N (mul x y)) := Iff.rfl

/-- Pointwise identity `N (mul (N x) y + mul x (N y) - N (mul x y)) = mul (N x) (N y)`. -/
theorem IsBilinNijenhuis.map_mul_eq {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) (x y : g) :
    N (mul (N x) y + mul x (N y) - N (mul x y)) = mul (N x) (N y) := (hN x y).symm

/-- The zero endomorphism is Nijenhuis for every `R`-bilinear multiplication `mul`. -/
theorem isBilinNijenhuis_zero (mul : g →ₗ[R] g →ₗ[R] g) :
    IsBilinNijenhuis mul (0 : Module.End R g) := by
  rw [isBilinNijenhuis_iff]; simp

/-- The identity endomorphism is Nijenhuis for every `R`-bilinear multiplication `mul`. -/
theorem isBilinNijenhuis_id (mul : g →ₗ[R] g →ₗ[R] g) :
    IsBilinNijenhuis mul LinearMap.id := by
  rw [isBilinNijenhuis_iff]; simp

/-- Any scalar multiple `c • N` of a bilinear Nijenhuis operator `N` is again Nijenhuis. -/
theorem IsBilinNijenhuis.smul {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) (c : R) : IsBilinNijenhuis mul (c • N) := by
  intro x y
  calc
    mul ((c • N) x) ((c • N) y) = c • c • mul (N x) (N y) := by simp
    _ = (c • N) (mul ((c • N) x) y + mul x ((c • N) y) - (c • N) (mul x y)) := by
          rw [hN x y]
          simp [← smul_add, ← smul_sub]

/-- Scaling by a unit `u : Rˣ` preserves and reflects `LinearMap.IsBilinNijenhuis`. -/
theorem isBilinNijenhuis_units_smul_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} (u : Rˣ) :
    IsBilinNijenhuis mul ((u : R) • N) ↔ IsBilinNijenhuis mul N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  simpa only [smul_smul, Units.inv_mul, one_smul] using h.smul ((u⁻¹ : Rˣ) : R)

/-- Every scalar multiple `c • LinearMap.id` is Nijenhuis for `mul`. -/
theorem isBilinNijenhuis_smul_id (mul : g →ₗ[R] g →ₗ[R] g) (c : R) :
    IsBilinNijenhuis mul (c • (LinearMap.id : Module.End R g)) := (isBilinNijenhuis_id mul).smul c

/-- Negation `-N` preserves and reflects `LinearMap.IsBilinNijenhuis`. -/
theorem isBilinNijenhuis_neg_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} :
    IsBilinNijenhuis mul (-N) ↔ IsBilinNijenhuis mul N := by
  have h := isBilinNijenhuis_units_smul_iff (mul := mul) (N := N) (-1 : Rˣ)
  rwa [Units.val_neg, Units.val_one, neg_one_smul] at h

private lemma isBilinNijenhuis_add_smul_id {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) (c : R) :
    IsBilinNijenhuis mul (N + c • LinearMap.id) := by
  intro x y
  have hxy := hN x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub,
    map_smul, smul_add] at hxy ⊢
  rw [hxy]; abel

/-- Affine scalar shift `N + c • LinearMap.id` preserves and reflects `IsBilinNijenhuis`. -/
theorem isBilinNijenhuis_add_smul_id_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} (c : R) :
    IsBilinNijenhuis mul (N + c • LinearMap.id) ↔ IsBilinNijenhuis mul N := by
  refine ⟨fun h ↦ ?_, fun h ↦ isBilinNijenhuis_add_smul_id h c⟩
  have h' := isBilinNijenhuis_add_smul_id h (-c)
  have heq : N + c • (LinearMap.id : Module.End R g) + (-c) • LinearMap.id = N := by
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  rwa [heq] at h'

/-- Complementary reflection `LinearMap.id - N` preserves and reflects `IsBilinNijenhuis`. -/
theorem isBilinNijenhuis_id_sub_iff {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g} :
    IsBilinNijenhuis mul (LinearMap.id - N) ↔ IsBilinNijenhuis mul N := by
  have heq : (LinearMap.id : Module.End R g) - N = -N + (1 : R) • LinearMap.id := by
    rw [one_smul, sub_eq_neg_add]
  rw [heq, isBilinNijenhuis_add_smul_id_iff, isBilinNijenhuis_neg_iff]

/-- If `N` is Nijenhuis for `mul₁` and `mul₂`, then `N` is Nijenhuis for `mul₁ + mul₂`. -/
theorem IsBilinNijenhuis.add_mul {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (h₁ : IsBilinNijenhuis mul₁ N) (h₂ : IsBilinNijenhuis mul₂ N) :
    IsBilinNijenhuis (mul₁ + mul₂) N := by
  intro x y
  have e₁ := h₁ x y; have e₂ := h₂ x y
  simp only [LinearMap.add_apply, map_add, map_sub] at e₁ e₂ ⊢
  rw [e₁, e₂]; abel

/-- If `N` is Nijenhuis for `mul`, then `N` is Nijenhuis for `k • mul`. -/
theorem IsBilinNijenhuis.smul_mul {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (h : IsBilinNijenhuis mul N) (k : R) :
    IsBilinNijenhuis (k • mul) N := by
  intro x y
  have e := h x y
  simp only [LinearMap.smul_apply, ← smul_add, ← smul_sub, map_smul, e]

/-- **Linear-pencil characterization**: `N` is Nijenhuis for every `R`-linear combination
`k₁ • mul₁ + k₂ • mul₂` if and only if `N` is Nijenhuis for both `mul₁` and `mul₂`. -/
theorem isBilinNijenhuis_forall_linear_comb_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} :
    (∀ k₁ k₂ : R, IsBilinNijenhuis (k₁ • mul₁ + k₂ • mul₂) N) ↔
      IsBilinNijenhuis mul₁ N ∧ IsBilinNijenhuis mul₂ N := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ k₁ k₂ ↦ (h₁.smul_mul k₁).add_mul (h₂.smul_mul k₂)⟩
  · simpa only [one_smul, zero_smul, add_zero] using h 1 0
  · simpa only [zero_smul, one_smul, zero_add] using h 0 1

/-- Deformed `R`-bilinear multiplication `x ·_N y = mul (N x) y + mul x (N y) - N (mul x y)`
associated to `mul` and `N : Module.End R g`. -/
@[expose] def nijenhuisBilin (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    g →ₗ[R] g →ₗ[R] g :=
  LinearMap.mk₂ R (fun x y ↦ mul (N x) y + mul x (N y) - N (mul x y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
    (fun c x y ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Definitional unfolding of `LinearMap.nijenhuisBilin`. -/
theorem nijenhuisBilin_def (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    nijenhuisBilin mul N =
      LinearMap.mk₂ R (fun x y ↦ mul (N x) y + mul x (N y) - N (mul x y))
        (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun c x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
        (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
        (fun c x y ↦ by simp only [map_smul, smul_add, smul_sub]) := rfl

@[simp, grind =]
theorem nijenhuisBilin_apply (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) (x y : g) :
    nijenhuisBilin mul N x y = mul (N x) y + mul x (N y) - N (mul x y) := rfl

@[simp] theorem nijenhuisBilin_zero_left (N : Module.End R g) :
    nijenhuisBilin (0 : g →ₗ[R] g →ₗ[R] g) N = 0 := by ext x y; simp

/-- Additivity of `LinearMap.nijenhuisBilin` in the multiplication argument. -/
theorem nijenhuisBilin_add_left (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    nijenhuisBilin (mul₁ + mul₂) N = nijenhuisBilin mul₁ N + nijenhuisBilin mul₂ N := by
  ext x y; simp only [nijenhuisBilin_apply, LinearMap.add_apply, map_add]
  abel

/-- Scalar linearity of `LinearMap.nijenhuisBilin` in the multiplication argument. -/
theorem nijenhuisBilin_smul_left (k : R) (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g) :
    nijenhuisBilin (k • mul) N = k • nijenhuisBilin mul N := by
  ext x y; simp [smul_add, smul_sub]

@[simp] theorem nijenhuisBilin_zero_right (mul : g →ₗ[R] g →ₗ[R] g) :
    nijenhuisBilin mul (0 : Module.End R g) = 0 := by ext x y; simp

@[simp] theorem nijenhuisBilin_id_right (mul : g →ₗ[R] g →ₗ[R] g) :
    nijenhuisBilin mul LinearMap.id = mul := by ext x y; simp

/-- Homomorphism property: a Nijenhuis operator `N` intertwines `nijenhuisBilin mul N` with `mul`,
`N (nijenhuisBilin mul N x y) = mul (N x) (N y)`. -/
theorem IsBilinNijenhuis.map_nijenhuisBilin {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) (x y : g) :
    N (nijenhuisBilin mul N x y) = mul (N x) (N y) := (hN x y).symm

/-- A Nijenhuis operator `N` intertwines the commutator bracket of `nijenhuisBilin mul N` with the
commutator bracket of `mul`. -/
theorem IsBilinNijenhuis.map_commBracket_nijenhuisBilin {mul : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (hN : IsBilinNijenhuis mul N) (x y : g) :
    N (commBracket (nijenhuisBilin mul N) x y) = commBracket mul (N x) (N y) := by
  rw [commBracket_apply, map_sub, hN.map_nijenhuisBilin, hN.map_nijenhuisBilin, ← commBracket_apply]

/-- A Nijenhuis operator `N` for `mul` remains a Nijenhuis operator for `nijenhuisBilin mul N`. -/
theorem IsBilinNijenhuis.isBilinNijenhuis_nijenhuisBilin {mul : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (hN : IsBilinNijenhuis mul N) :
    IsBilinNijenhuis (nijenhuisBilin mul N) N := by
  intro x y
  calc
    nijenhuisBilin mul N (N x) (N y)
      = N (mul (N (N x)) y + mul (N x) (N y) - N (mul (N x) y)) +
          N (mul (N x) (N y) + mul x (N (N y)) - N (mul x (N y))) -
          N (N (mul (N x) y + mul x (N y) - N (mul x y))) := by
        simp only [nijenhuisBilin_apply]
        rw [hN (N x) y, hN x (N y), hN x y]
    _ = N (nijenhuisBilin mul N (N x) y + nijenhuisBilin mul N x (N y) -
          N (nijenhuisBilin mul N x y)) := by
        simp only [nijenhuisBilin_apply]
        rw [← hN x y, ← map_add, ← map_sub]

/-- **Deformed associator identity**: for any `R`-bilinear multiplication `mul` and Nijenhuis
operator `N`, the associator of `nijenhuisBilin mul N` expands cleanly in terms of the associator
of `mul`. -/
theorem IsBilinNijenhuis.mulAssociator_nijenhuisBilin {mul : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (hN : IsBilinNijenhuis mul N) (x y z : g) :
    mulAssociator (nijenhuisBilin mul N) x y z =
      mulAssociator mul (N x) (N y) z + mulAssociator mul (N x) y (N z) +
        mulAssociator mul x (N y) (N z) -
        N (mulAssociator mul (N x) y z + mulAssociator mul x (N y) z +
          mulAssociator mul x y (N z)) +
        N (N (mulAssociator mul x y z)) := by
  have h_left : nijenhuisBilin mul N (nijenhuisBilin mul N x y) z =
      mul (mul (N x) (N y)) z + mul (mul (N x) y) (N z) + mul (mul x (N y)) (N z) -
        N (mul (mul (N x) y) z + mul (mul x (N y)) z + mul (mul x y) (N z)) +
        N (N (mul (mul x y) z)) := by
    have e₁ := hN (mul x y) z
    rw [nijenhuisBilin_apply, hN.map_nijenhuisBilin]
    simp only [nijenhuisBilin_apply, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply] at e₁ ⊢
    rw [e₁]; abel
  have h_right : nijenhuisBilin mul N x (nijenhuisBilin mul N y z) =
      mul (N x) (mul (N y) z) + mul (N x) (mul y (N z)) + mul x (mul (N y) (N z)) -
        N (mul (N x) (mul y z) + mul x (mul (N y) z) + mul x (mul y (N z))) +
        N (N (mul x (mul y z))) := by
    have e₂ := hN x (mul y z)
    rw [nijenhuisBilin_apply, hN.map_nijenhuisBilin]
    simp only [nijenhuisBilin_apply, map_add, map_sub] at e₂ ⊢
    rw [e₂]; abel
  rw [mulAssociator_apply, h_left, h_right]
  simp only [mulAssociator_apply, map_add, map_sub]; abel

/-- **Deformed left-symmetric multiplication theorem**: if `mul` is left-symmetric and `N` is a
Nijenhuis operator for `mul`, then the deformed product `nijenhuisBilin mul N` is left-symmetric. -/
theorem IsBilinNijenhuis.isLeftSymmetric_nijenhuisBilin {mul : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} (hmul : IsLeftSymmetric mul) (hN : IsBilinNijenhuis mul N) :
    IsLeftSymmetric (nijenhuisBilin mul N) := by
  intro x y z
  rw [hN.mulAssociator_nijenhuisBilin x y z, hN.mulAssociator_nijenhuisBilin y x z,
    hmul (N x) (N y) z, hmul (N x) y (N z), hmul x (N y) (N z),
    hmul (N x) y z, hmul x (N y) z, hmul x y (N z), hmul x y z]
  simp only [map_add]; abel

/-- Bundled non-unital `R`-algebra homomorphism
`BilinAlg (nijenhuisBilin mul N) →ₙₐ[R] BilinAlg mul` induced by a Nijenhuis operator `N`. -/
@[expose] def IsBilinNijenhuis.toBilinAlgHom {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) :
    BilinAlg (nijenhuisBilin mul N) →ₙₐ[R] BilinAlg mul where
  toFun x := ⟨N x.val⟩
  map_add' x y := by ext; simp
  map_zero' := by ext; simp
  map_mul' x y := by ext; exact hN.map_nijenhuisBilin x.val y.val
  map_smul' r x := by ext; simp

@[simp, grind =]
theorem IsBilinNijenhuis.toBilinAlgHom_val {mul : g →ₗ[R] g →ₗ[R] g} {N : Module.End R g}
    (hN : IsBilinNijenhuis mul N) (x : BilinAlg (nijenhuisBilin mul N)) :
    (hN.toBilinAlgHom x).val = N x.val := rfl
end BilinNijenhuis
end LinearMap

namespace LinearEquiv
/-- Conjugating an endomorphism `N` along `e : g ≃ₗ[R] g'` preserves and reflects
`LinearMap.IsBilinNijenhuis` with respect to `e.conjBilin mul`. -/
theorem isBilinNijenhuis_conj_iff {R g g' : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup g'] [Module R g'] (e : g ≃ₗ[R] g') {mul : g →ₗ[R] g →ₗ[R] g}
    {N : Module.End R g} :
    LinearMap.IsBilinNijenhuis (e.conjBilin mul) (e.conj N) ↔ LinearMap.IsBilinNijenhuis mul N := by
  rw [LinearMap.isBilinNijenhuis_def, LinearMap.isBilinNijenhuis_def]
  refine ⟨fun h x y ↦ ?_, fun h x' y' ↦ ?_⟩
  · have h' := h (e x) (e y)
    simp only [conjBilin_apply, conj_apply_apply, symm_apply_apply, ← map_add, ← map_sub] at h'
    exact e.injective h'
  · simp only [conjBilin_apply, conj_apply_apply, symm_apply_apply, ← map_add, ← map_sub]
    exact congrArg e (h (e.symm x') (e.symm y'))
end LinearEquiv

namespace LeftPreLieAlgebra
section NijenhuisSpecialization
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Typeclass specialization: for any Nijenhuis operator `N` on a `LeftPreLieAlgebra R A`, the
deformed bilinear product `nijenhuisBilin (LinearMap.mul R A) N` is left-symmetric. -/
theorem isLeftSymmetric_nijenhuisBilin {N : Module.End R A}
    (hN : LinearMap.IsBilinNijenhuis (LinearMap.mul R A) N) :
    LinearMap.IsLeftSymmetric (LinearMap.nijenhuisBilin (LinearMap.mul R A) N) :=
  hN.isLeftSymmetric_nijenhuisBilin LeftPreLieAlgebra.isLeftSymmetric_mul

/-- Bundled non-unital `R`-algebra homomorphism from the Nijenhuis-deformed left pre-Lie algebra
`BilinAlg (nijenhuisBilin (LinearMap.mul R A) N)` into `A`. -/
@[expose] def nijenhuisHom {N : Module.End R A}
    (hN : LinearMap.IsBilinNijenhuis (LinearMap.mul R A) N) :
    LinearMap.BilinAlg (LinearMap.nijenhuisBilin (LinearMap.mul R A) N) →ₙₐ[R] A where
  toFun x := N x.val
  map_add' x y := by simp
  map_zero' := by simp
  map_mul' x y := hN.map_nijenhuisBilin x.val y.val
  map_smul' r x := by simp

@[simp, grind =] theorem nijenhuisHom_apply {N : Module.End R A}
    (hN : LinearMap.IsBilinNijenhuis (LinearMap.mul R A) N)
    (x : LinearMap.BilinAlg (LinearMap.nijenhuisBilin (LinearMap.mul R A) N)) :
    nijenhuisHom hN x = N x.val := rfl
end NijenhuisSpecialization
end LeftPreLieAlgebra

/-! ### 4. Characteristic-Free Separation Witnesses over `[Nontrivial R]` -/

namespace LinearMap
section SeparationWitnesses
variable (R : Type*) [CommRing R]

/-- Non-scalar Nijenhuis operator `(x₁, x₂) ↦ (0, x₁)` on the non-associative left-symmetric
algebra `(R × R, nonAssocLeftSymmMul R)`. -/
@[expose] def nonScalarPreLieNijenhuis : Module.End R (R × R) where
  toFun x := (0, x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional unfolding of `LinearMap.nonScalarPreLieNijenhuis`. -/
theorem nonScalarPreLieNijenhuis_def :
    nonScalarPreLieNijenhuis R =
      { toFun := fun x : R × R ↦ (0, x.1)
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦ by ext <;> simp } := rfl

@[simp, grind =] theorem nonScalarPreLieNijenhuis_apply (x : R × R) :
    nonScalarPreLieNijenhuis R x = (0, x.1) := rfl

/-- `nonScalarPreLieNijenhuis R` is a Nijenhuis operator for `nonAssocLeftSymmMul R` over every
commutative ring `R`. -/
theorem isBilinNijenhuis_nonScalarPreLieNijenhuis :
    IsBilinNijenhuis (nonAssocLeftSymmMul R) (nonScalarPreLieNijenhuis R) := by
  intro x y
  ext <;> simp [nonAssocLeftSymmMul_apply]

/-- Over any nontrivial commutative ring `R`, `nonScalarPreLieNijenhuis R` is not a scalar multiple
of `LinearMap.id`. -/
theorem nonScalarPreLieNijenhuis_ne_smul_id [Nontrivial R] (c : R) :
    nonScalarPreLieNijenhuis R ≠ c • LinearMap.id := by
  intro h
  have h₁ := congrArg Prod.snd (DFunLike.congr_fun h (1, 0))
  simp only [nonScalarPreLieNijenhuis_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_snd, smul_zero] at h₁
  exact one_ne_zero h₁

/-- Over any nontrivial commutative ring `R`, the deformed left-symmetric multiplication induced by
`nonScalarPreLieNijenhuis R` is distinct from `nonAssocLeftSymmMul R`. -/
theorem nijenhuisBilin_nonScalarPreLieNijenhuis_ne [Nontrivial R] :
    nijenhuisBilin (nonAssocLeftSymmMul R) (nonScalarPreLieNijenhuis R) ≠
      nonAssocLeftSymmMul R := by
  intro h
  have h₁ := congrArg Prod.snd (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
  simp only [nijenhuisBilin_apply, nonScalarPreLieNijenhuis_apply, nonAssocLeftSymmMul_apply,
    Prod.snd_sub, Prod.snd_add, mul_one, mul_zero, zero_add, sub_zero] at h₁
  exact one_ne_zero h₁

/-- Coordinate-shift endomorphism `(x₁, x₂) ↦ (x₂, 0)` on `R × R`, failing the Nijenhuis identity
on `nonAssocLeftSymmMul R`. -/
@[expose] def nonPreLieNijenhuis : Module.End R (R × R) where
  toFun x := (x.2, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional unfolding of `LinearMap.nonPreLieNijenhuis`. -/
theorem nonPreLieNijenhuis_def :
    nonPreLieNijenhuis R =
      { toFun := fun x : R × R ↦ (x.2, 0)
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦ by ext <;> simp } := rfl

@[simp, grind =] theorem nonPreLieNijenhuis_apply (x : R × R) :
    nonPreLieNijenhuis R x = (x.2, 0) := rfl

/-- Over any nontrivial commutative ring `R`, `nonPreLieNijenhuis R` is not a Nijenhuis operator
for `nonAssocLeftSymmMul R`. -/
theorem not_isBilinNijenhuis_nonPreLieNijenhuis [Nontrivial R] :
    ¬ IsBilinNijenhuis (nonAssocLeftSymmMul R) (nonPreLieNijenhuis R) := by
  intro h
  have h₁ := congrArg Prod.fst (h (0, 1) (0, 1))
  simp only [nonPreLieNijenhuis_apply, nonAssocLeftSymmMul_apply, Prod.snd_sub, Prod.snd_add,
    one_mul, mul_zero, add_zero, sub_zero] at h₁
  exact zero_ne_one h₁

/-- Left multiplication `nonAssocLeftSymmMul R` preserves `commBracket (nonAssocLeftSymmMul R)`
(so it is a Lie representation of the sub-adjacent Lie algebra). -/
theorem map_commBracket_nonAssocLeftSymmMul (x y : R × R) :
    nonAssocLeftSymmMul R (commBracket (nonAssocLeftSymmMul R) x y) =
      nonAssocLeftSymmMul R x ∘ₗ nonAssocLeftSymmMul R y -
        nonAssocLeftSymmMul R y ∘ₗ nonAssocLeftSymmMul R x :=
  (isLeftSymmetric_nonAssocLeftSymmMul R).isLeftSymmetricRep_regular.map_commBracket x y

/-- Over any nontrivial commutative ring `R`, `nonAssocLeftSymmMul R` is nonzero. -/
theorem nonAssocLeftSymmMul_ne_zero [Nontrivial R] :
    nonAssocLeftSymmMul R ≠ 0 := by
  intro h
  have h₁ := congrArg Prod.snd (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (0, 1))
  simp only [nonAssocLeftSymmMul_apply, one_mul, LinearMap.zero_apply, Prod.snd_zero] at h₁
  exact one_ne_zero h₁

/-- Over any nontrivial commutative ring `R`, setting both `ρ` and `μ` equal to left multiplication
`nonAssocLeftSymmMul R` satisfies the left Lie-homomorphism condition yet fails the right-action
pre-Lie representation identity. -/
theorem not_isLeftSymmetricRep_self_nonAssocLeftSymmMul [Nontrivial R] :
    ¬ IsLeftSymmetricRep (nonAssocLeftSymmMul R) (nonAssocLeftSymmMul R)
        (nonAssocLeftSymmMul R) := by
  intro h
  have h₂ := h.mu_comp_mu_apply (1, 0) (1, 0) (0, 1)
  have hsnd := congrArg Prod.snd h₂
  simp only [nonAssocLeftSymmMul_apply, Prod.snd_sub, one_mul, mul_zero, zero_mul, sub_zero,
    sub_self] at hsnd
  exact one_ne_zero hsnd
end SeparationWitnesses
end LinearMap
