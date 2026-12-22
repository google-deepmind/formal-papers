module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import PaperLib.Geometry.Lie.ComplexProduct

import Mathlib.Tactic.Ring

/-!
# Relative Differential Operators, Coregular Pre-Lie Modules, Hessian Forms, and Nijenhuis Operators

Coordinate-free foundations over an arbitrary commutative ring `R` for four interconnected
structures in Lie and left pre-Lie geometry, proved under standard Lean axioms:

1. **Relative differential operators (Lie $1$-cocycles)**: `LieModule.IsRelativeDiffOp` and
   `LieModule.innerRelativeDiffOp`, together with basic algebraic closure properties.
2. **Symplectic structures on Lie algebras**: `LieAlgebra.IsSymplecticStructure`,
   `LieAlgebra.sympFlat`, equivalence with `LinearMap.IsSymplecticLieAlgebra`, and the coadjoint
   relative differential operator characterization of Lie $2$-cocycles.
3. **Coregular and regular representations of left pre-Lie algebras and Hessian structures**:
   `LeftPreLieAlgebra.CoregularDual` (the dual space with coregular action
   $\langle L^*_x \xi, y \rangle = -\xi(x \cdot y)$), `LeftPreLieAlgebra.RegularModule` (the
   regular representation $L_x y = x \cdot y$), `LeftPreLieAlgebra.IsHessianStructure`,
   `LeftPreLieAlgebra.hessFlat`, `LeftPreLieAlgebra.hessToDual`, the coregular relative
   differential operator characterization, and a characteristic-free non-abelian $2$-dimensional
   Hessian witness (`LeftPreLieAlgebra.hessianStructure_witness`).
4. **Nijenhuis operators, deformed brackets, and complex / para-complex operators**:
   `LieAlgebra.IsNijenhuisOp`, `LieAlgebra.deformedBracket`, `LieAlgebra.IsComplexOp`, and
   `LieAlgebra.IsParaComplexOp`.

## Main declarations

- `LieModule.IsRelativeDiffOp`, `LieModule.isRelativeDiffOp_def`, `LieModule.isRelativeDiffOp_iff`,
  `LieModule.isRelativeDiffOp_zero`, `LieModule.IsRelativeDiffOp.add`,
  `LieModule.IsRelativeDiffOp.neg`, `LieModule.IsRelativeDiffOp.sub`,
  `LieModule.IsRelativeDiffOp.smul`, `LieModule.innerRelativeDiffOp`,
  `LieModule.innerRelativeDiffOp_def`, `LieModule.innerRelativeDiffOp_apply`,
  `LieModule.isRelativeDiffOp_inner`
- `LieAlgebra.IsSymplecticStructure`, `LieAlgebra.isSymplecticStructure_def`,
  `LieAlgebra.isSymplecticStructure_iff`,
  `LieAlgebra.isSymplecticStructure_iff_isSymplecticLieAlgebra`, `LieAlgebra.sympFlat`,
  `LieAlgebra.sympFlat_def`, `LieAlgebra.sympFlat_apply_apply`,
  `LieAlgebra.isRelativeDiffOp_sympFlat_iff_isLieTwoCocycle`
- `LeftPreLieAlgebra.CoregularDual`, `LeftPreLieAlgebra.CoregularDual.equivDual`,
  `LeftPreLieAlgebra.CoregularDual.lie_toDual_apply`, `LeftPreLieAlgebra.RegularModule`,
  `LeftPreLieAlgebra.RegularModule.equiv`, `LeftPreLieAlgebra.RegularModule.lie_toPreLie`,
  `LeftPreLieAlgebra.IsHessianStructure`, `LeftPreLieAlgebra.isHessianStructure_def`,
  `LeftPreLieAlgebra.isHessianStructure_iff`, `LeftPreLieAlgebra.hessFlat`,
  `LeftPreLieAlgebra.hessFlat_def`, `LeftPreLieAlgebra.hessFlat_apply_toDual_apply`,
  `LeftPreLieAlgebra.isRelativeDiffOp_hessFlat_iff`, `LeftPreLieAlgebra.hessToDual`,
  `LeftPreLieAlgebra.hessToDual_apply_toDual_apply`, `LeftPreLieAlgebra.hessianWitnessMul`,
  `LeftPreLieAlgebra.hessianWitnessForm`, `LeftPreLieAlgebra.hessianStructure_witness`
- `LieAlgebra.IsNijenhuisOp`, `LieAlgebra.isNijenhuisOp_def`, `LieAlgebra.isNijenhuisOp_iff`,
  `LieAlgebra.isNijenhuisOp_zero`, `LieAlgebra.isNijenhuisOp_id`, `LieAlgebra.deformedBracket`,
  `LieAlgebra.deformedBracket_def`, `LieAlgebra.deformedBracket_apply`,
  `LieAlgebra.deformedBracket_zero`, `LieAlgebra.deformedBracket_id`, `LieAlgebra.IsComplexOp`,
  `LieAlgebra.isComplexOp_def`, `LieAlgebra.isComplexOp_iff`, `LieAlgebra.IsParaComplexOp`,
  `LieAlgebra.isParaComplexOp_def`, `LieAlgebra.isParaComplexOp_iff`

## References

* Sofiane Bouarroudj, Jiefeng Liu, Liwen Zhang, *Hyper relative differential operators on Lie
  algebras*, arXiv:2604.18927 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Relative Differential Operators -/

namespace LieModule

section RelativeDiffOp

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A linear map $d : L \to V$ into an $L$-module $V$ is a *relative differential operator* (or
Lie $1$-cocycle) if $d[x, y] = x \cdot d(y) - y \cdot d(x)$ for all $x, y \in L$. -/
@[expose] def IsRelativeDiffOp (d : L →ₗ[R] V) : Prop :=
  ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆

/-- Definitional unfolding of `LieModule.IsRelativeDiffOp`. -/
theorem isRelativeDiffOp_def (d : L →ₗ[R] V) :
    IsRelativeDiffOp d = ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆ := rfl

/-- Pointwise characterization of `LieModule.IsRelativeDiffOp`. -/
@[simp, grind =]
theorem isRelativeDiffOp_iff {d : L →ₗ[R] V} :
    IsRelativeDiffOp d ↔ ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆ := Iff.rfl

/-- The zero linear map $0 : L \to V$ is a relative differential operator. -/
theorem isRelativeDiffOp_zero : IsRelativeDiffOp (0 : L →ₗ[R] V) := by
  intro x y; simp

/-- The sum of two relative differential operators is a relative differential operator. -/
theorem IsRelativeDiffOp.add {d₁ d₂ : L →ₗ[R] V} (h₁ : IsRelativeDiffOp d₁)
    (h₂ : IsRelativeDiffOp d₂) : IsRelativeDiffOp (d₁ + d₂) := by
  intro x y
  simp only [LinearMap.add_apply, lie_add, isRelativeDiffOp_iff.mp h₁ x y,
    isRelativeDiffOp_iff.mp h₂ x y]
  abel

/-- Negation preserves relative differential operators. -/
theorem IsRelativeDiffOp.neg {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    IsRelativeDiffOp (-d) := by
  intro x y
  simp only [LinearMap.neg_apply, lie_neg, isRelativeDiffOp_iff.mp hd x y]
  abel

/-- The difference of two relative differential operators is a relative differential operator. -/
theorem IsRelativeDiffOp.sub {d₁ d₂ : L →ₗ[R] V} (h₁ : IsRelativeDiffOp d₁)
    (h₂ : IsRelativeDiffOp d₂) : IsRelativeDiffOp (d₁ - d₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

end RelativeDiffOp

section InnerRelativeDiffOp

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Scalar multiplication preserves relative differential operators. -/
theorem IsRelativeDiffOp.smul (c : R) {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    IsRelativeDiffOp (c • d) := by
  intro x y
  simp only [LinearMap.smul_apply, lie_smul, isRelativeDiffOp_iff.mp hd x y, smul_sub]

/-- The inner relative differential operator $x \mapsto x \cdot u$ determined by $u \in V$. -/
@[expose] def innerRelativeDiffOp (u : V) : L →ₗ[R] V :=
  (LieDerivation.inner R L V u).toLinearMap

/-- Definitional unfolding of `LieModule.innerRelativeDiffOp`. -/
theorem innerRelativeDiffOp_def (u : V) :
    innerRelativeDiffOp (R := R) (L := L) u = (LieDerivation.inner R L V u).toLinearMap := rfl

/-- Pointwise evaluation of `LieModule.innerRelativeDiffOp`. -/
@[simp, grind =]
theorem innerRelativeDiffOp_apply (u : V) (x : L) :
    innerRelativeDiffOp (R := R) (L := L) u x = ⁅x, u⁆ := rfl

/-- Every inner map $x \mapsto x \cdot u$ is a relative differential operator. -/
theorem isRelativeDiffOp_inner (u : V) :
    IsRelativeDiffOp (innerRelativeDiffOp (R := R) (L := L) u) :=
  (LieDerivation.inner R L V u).leibniz'

end InnerRelativeDiffOp

end LieModule

/-! ### 2. Symplectic Structures on Lie Algebras -/

namespace LieAlgebra

section Symplectic

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A *symplectic structure* on a Lie algebra $L$ is a nondegenerate alternating bilinear
$2$-cocycle $\omega : L \times L \to R$. -/
@[expose] def IsSymplecticStructure (ω : LinearMap.BilinForm R L) : Prop :=
  ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle

/-- Definitional unfolding of `LieAlgebra.IsSymplecticStructure`. -/
theorem isSymplecticStructure_def (ω : LinearMap.BilinForm R L) :
    IsSymplecticStructure ω = (ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle) := rfl

/-- Pointwise characterization of `LieAlgebra.IsSymplecticStructure`. -/
@[simp, grind =]
theorem isSymplecticStructure_iff {ω : LinearMap.BilinForm R L} :
    IsSymplecticStructure ω ↔ ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle := Iff.rfl

/-- Bridge between `LieAlgebra.IsSymplecticStructure` and `LinearMap.IsSymplecticLieAlgebra`. -/
theorem isSymplecticStructure_iff_isSymplecticLieAlgebra (ω : LinearMap.BilinForm R L) :
    IsSymplecticStructure ω ↔ LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω := by
  rw [isSymplecticStructure_iff, LinearMap.isSymplecticLieAlgebra_lieBracket_iff]

/-- The musical flat map $\omega^\natural : L \to L^*$ defined by
$\langle \omega^\natural(x), y \rangle = \omega(x, y)$. -/
@[expose] def sympFlat (ω : LinearMap.BilinForm R L) : L →ₗ[R] Module.Dual R L := ω

/-- Definitional unfolding of `LieAlgebra.sympFlat`. -/
theorem sympFlat_def (ω : LinearMap.BilinForm R L) : sympFlat ω = ω := rfl

/-- Pointwise evaluation of `LieAlgebra.sympFlat`. -/
@[simp, grind =]
theorem sympFlat_apply_apply (ω : LinearMap.BilinForm R L) (x y : L) :
    sympFlat ω x y = ω x y := rfl

/-- An alternating bilinear form $\omega$ is a Lie $2$-cocycle if and only if $\omega^\natural$ is
a relative differential operator with respect to the coadjoint representation. -/
theorem isRelativeDiffOp_sympFlat_iff_isLieTwoCocycle {ω : LinearMap.BilinForm R L}
    (halt : ω.IsAlt) : LieModule.IsRelativeDiffOp (sympFlat ω) ↔ ω.IsLieTwoCocycle := by
  rw [LieModule.isRelativeDiffOp_iff, LinearMap.BilinForm.isLieTwoCocycle_iff]
  constructor
  · intro h x y z
    have hxyz := congrArg (fun f : Module.Dual R L ↦ f z) (h x y)
    simp only [sympFlat_apply_apply, LinearMap.sub_apply, Module.Dual.lie_apply] at hxyz
    have h1 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := (halt.neg_eq x ⁅y, z⁆).symm
    have h2 : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, halt.neg_eq]
    rw [hxyz, h1, h2]
    abel
  · intro h x y
    ext z
    simp only [sympFlat_apply_apply, LinearMap.sub_apply, Module.Dual.lie_apply]
    have hxyz := h x y z
    have h1 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := (halt.neg_eq x ⁅y, z⁆).symm
    have h2 : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, halt.neg_eq]
    rw [h1, h2] at hxyz
    exact eq_of_sub_eq_zero (by rw [← hxyz]; abel)

end Symplectic

end LieAlgebra

/-! ### 3. Coregular and Regular Pre-Lie Modules and Hessian Structures -/

namespace LeftPreLieAlgebra

/-- The dual space of a left pre-Lie algebra $A$ equipped with the coregular representation
$\langle L^*_x \xi, y \rangle = -\langle \xi, x \cdot y \rangle$ of the sub-adjacent Lie algebra.
-/
@[ext]
structure CoregularDual (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Underlying linear functional in `Module.Dual R A`. -/
  toDual : Module.Dual R A

namespace CoregularDual

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

instance : Zero (CoregularDual R A) := ⟨⟨0⟩⟩

instance : Inhabited (CoregularDual R A) := ⟨0⟩

instance : Add (CoregularDual R A) := ⟨fun ξ η ↦ ⟨ξ.toDual + η.toDual⟩⟩

instance : Neg (CoregularDual R A) := ⟨fun ξ ↦ ⟨-ξ.toDual⟩⟩

instance : Sub (CoregularDual R A) := ⟨fun ξ η ↦ ⟨ξ.toDual - η.toDual⟩⟩

instance : SMul ℕ (CoregularDual R A) := ⟨fun n ξ ↦ ⟨n • ξ.toDual⟩⟩

instance : SMul ℤ (CoregularDual R A) := ⟨fun z ξ ↦ ⟨z • ξ.toDual⟩⟩

instance : SMul R (CoregularDual R A) := ⟨fun r ξ ↦ ⟨r • ξ.toDual⟩⟩

/-- Underlying linear functional of zero in `CoregularDual`. -/
@[simp, grind =] theorem toDual_zero : (0 : CoregularDual R A).toDual = 0 := rfl

/-- Underlying linear functional of a sum in `CoregularDual`. -/
@[simp, grind =] theorem toDual_add (ξ η : CoregularDual R A) :
    (ξ + η).toDual = ξ.toDual + η.toDual := rfl

/-- Underlying linear functional of a negation in `CoregularDual`. -/
@[simp, grind =] theorem toDual_neg (ξ : CoregularDual R A) :
    (-ξ).toDual = -ξ.toDual := rfl

/-- Underlying linear functional of a difference in `CoregularDual`. -/
@[simp, grind =] theorem toDual_sub (ξ η : CoregularDual R A) :
    (ξ - η).toDual = ξ.toDual - η.toDual := rfl

/-- Underlying linear functional of a scalar multiple in `CoregularDual`. -/
@[simp, grind =] theorem toDual_smul (r : R) (ξ : CoregularDual R A) :
    (r • ξ).toDual = r • ξ.toDual := rfl

instance : AddCommGroup (CoregularDual R A) :=
  Function.Injective.addCommGroup CoregularDual.toDual (fun _ _ h ↦ CoregularDual.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (CoregularDual R A) :=
  Function.Injective.module R
    { toFun := CoregularDual.toDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CoregularDual.ext h) (fun _ _ ↦ rfl)

variable (R A) in
/-- Canonical $R$-linear equivalence `CoregularDual R A ≃ₗ[R] Module.Dual R A`. -/
@[expose] def equivDual : CoregularDual R A ≃ₗ[R] Module.Dual R A where
  toFun ξ := ξ.toDual
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `CoregularDual.equivDual`. -/
@[simp, grind =]
theorem equivDual_apply (ξ : CoregularDual R A) : equivDual R A ξ = ξ.toDual := rfl

/-- Pointwise evaluation of `(CoregularDual.equivDual R A).symm`. -/
@[simp, grind =]
theorem equivDual_symm_apply (f : Module.Dual R A) :
    (equivDual R A).symm f = ⟨f⟩ := rfl

end Basic

section CoregularModule

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

instance : Bracket A (CoregularDual R A) where
  bracket a ξ := ⟨LeftPreLieAlgebra.dualLieHom R A a ξ.toDual⟩

/-- Evaluation of the coregular Lie bracket $\langle L^*_x \xi, y \rangle = -\xi(x \cdot y)$. -/
@[simp, grind =]
theorem lie_toDual_apply (x y : A) (ξ : CoregularDual R A) :
    ⁅x, ξ⁆.toDual y = -ξ.toDual (x * y) := rfl

instance : LieRingModule A (CoregularDual R A) where
  add_lie x y ξ := by
    ext z
    simp only [lie_toDual_apply, toDual_add, LinearMap.add_apply, add_mul, map_add, neg_add]
  lie_add x ξ η := by
    ext z
    simp only [lie_toDual_apply, toDual_add, LinearMap.add_apply, neg_add]
  leibniz_lie x y ξ := by
    ext z
    simp only [lie_toDual_apply, toDual_add, LinearMap.add_apply]
    have hbr : ⁅x, y⁆ = x * y - y * x := rfl
    have hass : (x * y) * z - x * (y * z) = (y * x) * z - y * (x * z) :=
      LeftPreLieRing.assoc_symm x y z
    have hlin : (x * y - y * x) * z = x * (y * z) - y * (x * z) := by
      rw [sub_mul]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hass]; abel)
    rw [hbr, hlin, map_sub, neg_sub]
    abel

instance : LieModule R A (CoregularDual R A) where
  smul_lie r x ξ := by
    ext z
    simp only [lie_toDual_apply, toDual_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul,
      smul_neg]
  lie_smul r x ξ := by
    ext z
    simp only [lie_toDual_apply, toDual_smul, LinearMap.smul_apply, smul_neg]

end CoregularModule

end CoregularDual

/-- A left pre-Lie algebra $A$ equipped with its regular representation $L_x y = x \cdot y$
of the sub-adjacent Lie algebra $A^c$. -/
@[ext]
structure RegularModule (A : Type*) where
  /-- Underlying element of the left pre-Lie algebra $A$. -/
  toPreLie : A

namespace RegularModule

section Basic

variable {R A : Type*}

instance [Zero A] : Zero (RegularModule A) := ⟨⟨0⟩⟩

instance [Zero A] : Inhabited (RegularModule A) := ⟨0⟩

instance [Add A] : Add (RegularModule A) := ⟨fun x y ↦ ⟨x.toPreLie + y.toPreLie⟩⟩

instance [Neg A] : Neg (RegularModule A) := ⟨fun x ↦ ⟨-x.toPreLie⟩⟩

instance [Sub A] : Sub (RegularModule A) := ⟨fun x y ↦ ⟨x.toPreLie - y.toPreLie⟩⟩

instance [SMul R A] : SMul R (RegularModule A) := ⟨fun r x ↦ ⟨r • x.toPreLie⟩⟩

/-- Underlying element of zero in `RegularModule`. -/
@[simp, grind =] theorem toPreLie_zero [Zero A] : (0 : RegularModule A).toPreLie = 0 := rfl

/-- Underlying element of a sum in `RegularModule`. -/
@[simp, grind =] theorem toPreLie_add [Add A] (x y : RegularModule A) :
    (x + y).toPreLie = x.toPreLie + y.toPreLie := rfl

/-- Underlying element of a negation in `RegularModule`. -/
@[simp, grind =] theorem toPreLie_neg [Neg A] (x : RegularModule A) :
    (-x).toPreLie = -x.toPreLie := rfl

/-- Underlying element of a difference in `RegularModule`. -/
@[simp, grind =] theorem toPreLie_sub [Sub A] (x y : RegularModule A) :
    (x - y).toPreLie = x.toPreLie - y.toPreLie := rfl

/-- Underlying element of a scalar multiple in `RegularModule`. -/
@[simp, grind =] theorem toPreLie_smul [SMul R A] (r : R) (x : RegularModule A) :
    (r • x).toPreLie = r • x.toPreLie := rfl

instance [AddCommGroup A] : AddCommGroup (RegularModule A) :=
  Function.Injective.addCommGroup RegularModule.toPreLie (fun _ _ h ↦ RegularModule.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [CommRing R] [AddCommGroup A] [Module R A] : Module R (RegularModule A) :=
  Function.Injective.module R
    { toFun := RegularModule.toPreLie, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ RegularModule.ext h) (fun _ _ ↦ rfl)

variable (R A) in
/-- Canonical $R$-linear equivalence `RegularModule A ≃ₗ[R] A`. -/
@[expose] def equiv [CommRing R] [AddCommGroup A] [Module R A] : RegularModule A ≃ₗ[R] A where
  toFun x := x.toPreLie
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `RegularModule.equiv`. -/
@[simp, grind =]
theorem equiv_apply [CommRing R] [AddCommGroup A] [Module R A] (x : RegularModule A) :
    equiv R A x = x.toPreLie := rfl

/-- Pointwise evaluation of `(RegularModule.equiv R A).symm`. -/
@[simp, grind =]
theorem equiv_symm_apply [CommRing R] [AddCommGroup A] [Module R A] (a : A) :
    (equiv R A).symm a = ⟨a⟩ := rfl

end Basic

section RegModule

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

instance : Bracket A (RegularModule A) where
  bracket x y := ⟨x * y.toPreLie⟩

/-- Evaluation of the regular Lie action $L_x y = x \cdot y$. -/
@[simp, grind =]
theorem lie_toPreLie (x : A) (y : RegularModule A) :
    ⁅x, y⁆.toPreLie = x * y.toPreLie := rfl

instance : LieRingModule A (RegularModule A) where
  add_lie x y z := by ext; simp [add_mul]
  lie_add x y z := by ext; simp [mul_add]
  leibniz_lie x y z := by
    ext
    simp only [lie_toPreLie, toPreLie_add]
    have hbr : ⁅x, y⁆ = x * y - y * x := rfl
    have hass : (x * y) * z.toPreLie - x * (y * z.toPreLie) =
        (y * x) * z.toPreLie - y * (x * z.toPreLie) :=
      LeftPreLieRing.assoc_symm x y z.toPreLie
    rw [hbr, sub_mul]
    exact eq_of_sub_eq_zero (by
      calc x * (y * z.toPreLie) -
            (x * y * z.toPreLie - y * x * z.toPreLie + y * (x * z.toPreLie))
          = (y * x * z.toPreLie - y * (x * z.toPreLie)) -
              (x * y * z.toPreLie - x * (y * z.toPreLie)) := by abel
        _ = 0 := sub_eq_zero.mpr hass.symm)

instance : LieModule R A (RegularModule A) where
  smul_lie r x y := by ext; simp [smul_mul_assoc]
  lie_smul r x y := by ext; simp [mul_smul_comm]

end RegModule

end RegularModule

section HessianDefs

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- A *Hessian structure* on a left pre-Lie algebra $A$ is a symmetric nondegenerate bilinear form
$\mathscr{B} : A \times A \to R$ satisfying the Hessian cocycle identity
$\mathscr{B}(x \cdot y, z) - \mathscr{B}(x, y \cdot z) =
\mathscr{B}(y \cdot x, z) - \mathscr{B}(y, x \cdot z)$. -/
@[expose] def IsHessianStructure (B : LinearMap.BilinForm R A) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z)

/-- Definitional unfolding of `LeftPreLieAlgebra.IsHessianStructure`. -/
theorem isHessianStructure_def (B : LinearMap.BilinForm R A) :
    IsHessianStructure B =
      (B.IsSymm ∧ B.Nondegenerate ∧
        ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z)) := rfl

/-- Pointwise characterization of `LeftPreLieAlgebra.IsHessianStructure`. -/
@[simp, grind =]
theorem isHessianStructure_iff {B : LinearMap.BilinForm R A} :
    IsHessianStructure B ↔
      B.IsSymm ∧ B.Nondegenerate ∧
        ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z) := Iff.rfl

/-- The musical flat map $\mathscr{B}^\natural : A \to A^*$ valued in `CoregularDual R A`. -/
@[expose] def hessFlat (B : LinearMap.BilinForm R A) : A →ₗ[R] CoregularDual R A :=
  (CoregularDual.equivDual R A).symm.toLinearMap.comp B

/-- Definitional unfolding of `LeftPreLieAlgebra.hessFlat`. -/
theorem hessFlat_def (B : LinearMap.BilinForm R A) :
    hessFlat B = (CoregularDual.equivDual R A).symm.toLinearMap.comp B := rfl

/-- Pointwise evaluation of `LeftPreLieAlgebra.hessFlat`. -/
@[simp, grind =]
theorem hessFlat_apply_toDual_apply (B : LinearMap.BilinForm R A) (x y : A) :
    (hessFlat B x).toDual y = B x y := rfl

/-- A bilinear form $B$ on a left pre-Lie algebra $A$ satisfies the Hessian cocycle identity if
and only if `hessFlat B` is a relative differential operator into `CoregularDual R A`. -/
theorem isRelativeDiffOp_hessFlat_iff (B : LinearMap.BilinForm R A) :
    LieModule.IsRelativeDiffOp (hessFlat B) ↔
      ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z) := by
  rw [LieModule.isRelativeDiffOp_iff]
  constructor
  · intro h x y z
    have hxyz := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual z) (h x y)
    simp only [hessFlat_apply_toDual_apply, CoregularDual.toDual_sub, LinearMap.sub_apply,
      CoregularDual.lie_toDual_apply] at hxyz
    have hbr : B ⁅x, y⁆ z = B (x * y) z - B (y * x) z := by
      change B (x * y - y * x) z = _; simp [map_sub]
    rw [hbr] at hxyz
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hxyz]; abel)
  · intro h x y
    ext z
    simp only [hessFlat_apply_toDual_apply, CoregularDual.toDual_sub, LinearMap.sub_apply,
      CoregularDual.lie_toDual_apply]
    have hbr : B ⁅x, y⁆ z = B (x * y) z - B (y * x) z := by
      change B (x * y - y * x) z = _; simp [map_sub]
    have hxyz := h x y z
    rw [hbr]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hxyz]; abel)

end HessianDefs

section HessianFiniteDimDefs

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Coregular dual equivalence $A \simeq_K \mathrm{CoregularDual}\,K\,A$ induced by a
nondegenerate bilinear form $B$. -/
@[expose] noncomputable def hessToDual (B : LinearMap.BilinForm K A) (hnd : B.Nondegenerate) :
    A ≃ₗ[K] CoregularDual K A :=
  (B.toDual hnd).trans (CoregularDual.equivDual K A).symm

/-- Pointwise evaluation of `LeftPreLieAlgebra.hessToDual`. -/
@[simp, grind =]
theorem hessToDual_apply_toDual_apply (B : LinearMap.BilinForm K A) (hnd : B.Nondegenerate)
    (x y : A) : (hessToDual B hnd x).toDual y = B x y := rfl

end HessianFiniteDimDefs

section HessianWitness

variable (R : Type*) [CommRing R]

/-- Standard $2$-dimensional left-symmetric multiplication on $R \times R$ given by
$(x_1, x_2) \cdot (y_1, y_2) = (2 x_1 y_1 + 2 x_2 y_2, x_1 y_2)$, with non-abelian commutator
$[(1, 0), (0, 1)] = (0, 1)$. -/
def hessianWitnessMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (2 * x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Pointwise evaluation of `LeftPreLieAlgebra.hessianWitnessMul`. -/
@[simp, grind =]
theorem hessianWitnessMul_apply (x y : R × R) :
    hessianWitnessMul R x y = (2 * x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2) := by rfl

/-- `hessianWitnessMul R` is left-symmetric over every commutative ring `R`. -/
theorem isLeftSymmetric_hessianWitnessMul :
    LinearMap.IsLeftSymmetric (hessianWitnessMul R) := by
  intro x y z
  ext <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- The standard Euclidean bilinear form on `LinearMap.BilinAlg (hessianWitnessMul R)`. -/
def hessianWitnessForm : LinearMap.BilinForm R (LinearMap.BilinAlg (hessianWitnessMul R)) :=
  LinearMap.mk₂ R (fun x y ↦ x.val.1 * y.val.1 + x.val.2 * y.val.2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Pointwise evaluation of `LeftPreLieAlgebra.hessianWitnessForm`. -/
@[simp, grind =]
theorem hessianWitnessForm_apply (x y : LinearMap.BilinAlg (hessianWitnessMul R)) :
    hessianWitnessForm R x y = x.val.1 * y.val.1 + x.val.2 * y.val.2 := by rfl

/-- Characteristic-free non-degenerate witness: over every nontrivial commutative ring `R`,
`LinearMap.BilinAlg (hessianWitnessMul R)` is a non-abelian left pre-Lie algebra carrying the
Hessian structure `hessianWitnessForm R`, whose musical flat map `hessFlat` is a relative
differential operator into `CoregularDual`. -/
theorem hessianStructure_witness [Nontrivial R] :
    let _ := LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_hessianWitnessMul R)
    let _ := LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_hessianWitnessMul R)
    IsHessianStructure (hessianWitnessForm R) ∧
      LieModule.IsRelativeDiffOp (hessFlat (hessianWitnessForm R)) ∧
      ∃ x y : LinearMap.BilinAlg (hessianWitnessMul R), ⁅x, y⁆ ≠ 0 := by
  let _ := LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_hessianWitnessMul R)
  let _ := LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_hessianWitnessMul R)
  have hsymm : (hessianWitnessForm R).IsSymm :=
    ⟨fun _ _ ↦ by simp only [hessianWitnessForm_apply]; ring⟩
  have hnd : (hessianWitnessForm R).Nondegenerate :=
    ⟨fun x hx ↦ LinearMap.BilinAlg.ext (Prod.ext (by simpa using hx ⟨(1, 0)⟩)
      (by simpa using hx ⟨(0, 1)⟩)),
     fun y hy ↦ LinearMap.BilinAlg.ext (Prod.ext (by simpa using hy ⟨(1, 0)⟩)
      (by simpa using hy ⟨(0, 1)⟩))⟩
  have hcoc : ∀ x y z : LinearMap.BilinAlg (hessianWitnessMul R),
      hessianWitnessForm R (x * y) z - hessianWitnessForm R x (y * z) =
        hessianWitnessForm R (y * x) z - hessianWitnessForm R y (x * z) := by
    intro x y z
    simp only [hessianWitnessForm_apply, LinearMap.BilinAlg.mul_val, hessianWitnessMul_apply]
    ring
  refine ⟨⟨hsymm, hnd, hcoc⟩, (isRelativeDiffOp_hessFlat_iff (hessianWitnessForm R)).mpr hcoc,
    ⟨(1, 0)⟩, ⟨(0, 1)⟩, ?_⟩
  intro h
  have h2 := congrArg (fun u : LinearMap.BilinAlg (hessianWitnessMul R) ↦ u.val.2) h
  have hbr : (⁅(⟨(1, 0)⟩ : LinearMap.BilinAlg (hessianWitnessMul R)),
      (⟨(0, 1)⟩ : LinearMap.BilinAlg (hessianWitnessMul R))⁆).val =
      hessianWitnessMul R (1, 0) (0, 1) - hessianWitnessMul R (0, 1) (1, 0) := rfl
  rw [hbr] at h2
  simp only [hessianWitnessMul_apply, Prod.snd_sub, LinearMap.BilinAlg.zero_val, mul_one,
    zero_mul, sub_zero] at h2
  exact one_ne_zero h2

end HessianWitness

end LeftPreLieAlgebra

/-! ### 4. Nijenhuis Operators, Deformed Brackets, and Complex / Para-Complex Operators -/

namespace LieAlgebra

section NijenhuisDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear endomorphism $N : L \to L$ is a *Nijenhuis operator* on the Lie algebra $L$ if its
Nijenhuis torsion vanishes: $[N(x), N(y)] = N([N(x), y] + [x, N(y)] - N[x, y])$. -/
@[expose] def IsNijenhuisOp (N : Module.End R L) : Prop :=
  LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket R L) N = 0

/-- Definitional unfolding of `LieAlgebra.IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (N : Module.End R L) :
    IsNijenhuisOp N = (LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket R L) N = 0) := rfl

/-- Pointwise characterization of `LieAlgebra.IsNijenhuisOp`. -/
@[simp, grind =]
theorem isNijenhuisOp_iff {N : Module.End R L} :
    IsNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) := by
  rw [isNijenhuisOp_def, LinearMap.ext_iff₂]
  refine forall₂_congr fun x y ↦ ?_
  simp only [LinearMap.nijenhuisTorsion_apply, LieAlgebra.lieBracket_apply,
    LinearMap.zero_apply, map_sub, map_add]
  constructor
  · intro h
    exact eq_of_sub_eq_zero (by rw [← h]; abel)
  · intro h
    rw [h]; abel

/-- The zero endomorphism is a Nijenhuis operator. -/
theorem isNijenhuisOp_zero : IsNijenhuisOp (0 : Module.End R L) := by
  rw [isNijenhuisOp_iff]; intro x y; simp

/-- The identity endomorphism is a Nijenhuis operator. -/
theorem isNijenhuisOp_id : IsNijenhuisOp (LinearMap.id : Module.End R L) := by
  rw [isNijenhuisOp_iff]; intro x y; simp

/-- The deformed bracket $[x, y]_N = [N(x), y] + [x, N(y)] - N[x, y]$ induced by a linear
endomorphism $N : L \to L$. -/
@[expose] def deformedBracket (N : Module.End R L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)
    (fun _ _ _ ↦ by simp only [map_add, add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_lie, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul, smul_add, smul_sub])

/-- Definitional unfolding of `LieAlgebra.deformedBracket`. -/
theorem deformedBracket_def (N : Module.End R L) (x y : L) :
    deformedBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ := rfl

/-- Pointwise evaluation of `LieAlgebra.deformedBracket`. -/
@[simp, grind =]
theorem deformedBracket_apply (N : Module.End R L) (x y : L) :
    deformedBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ := rfl

/-- The deformed bracket of the zero endomorphism vanishes identically. -/
@[simp]
theorem deformedBracket_zero : deformedBracket (0 : Module.End R L) = 0 := by
  ext x y; simp

/-- The deformed bracket of the identity endomorphism is the original Lie bracket. -/
@[simp]
theorem deformedBracket_id :
    deformedBracket (LinearMap.id : Module.End R L) = LieAlgebra.lieBracket R L := by
  ext x y; simp

/-- A *complex structure* (in the Nijenhuis sense) on $L$ is a Nijenhuis operator $N$ satisfying
$N^2 = -\mathrm{id}_L$. -/
@[expose] def IsComplexOp (N : Module.End R L) : Prop :=
  N ∘ₗ N = -LinearMap.id ∧ IsNijenhuisOp N

/-- Definitional unfolding of `LieAlgebra.IsComplexOp`. -/
theorem isComplexOp_def (N : Module.End R L) :
    IsComplexOp N = (N ∘ₗ N = -LinearMap.id ∧ IsNijenhuisOp N) := rfl

/-- Pointwise characterization of `LieAlgebra.IsComplexOp`. -/
@[simp, grind =]
theorem isComplexOp_iff {N : Module.End R L} :
    IsComplexOp N ↔ N ∘ₗ N = -LinearMap.id ∧ IsNijenhuisOp N := Iff.rfl

/-- A *para-complex structure* (in the Nijenhuis sense) on $L$ is a Nijenhuis operator $N$
satisfying $N^2 = \mathrm{id}_L$. -/
@[expose] def IsParaComplexOp (N : Module.End R L) : Prop :=
  N ∘ₗ N = LinearMap.id ∧ IsNijenhuisOp N

/-- Definitional unfolding of `LieAlgebra.IsParaComplexOp`. -/
theorem isParaComplexOp_def (N : Module.End R L) :
    IsParaComplexOp N = (N ∘ₗ N = LinearMap.id ∧ IsNijenhuisOp N) := rfl

/-- Pointwise characterization of `LieAlgebra.IsParaComplexOp`. -/
@[simp, grind =]
theorem isParaComplexOp_iff {N : Module.End R L} :
    IsParaComplexOp N ↔ N ∘ₗ N = LinearMap.id ∧ IsNijenhuisOp N := Iff.rfl

end NijenhuisDefs

end LieAlgebra
