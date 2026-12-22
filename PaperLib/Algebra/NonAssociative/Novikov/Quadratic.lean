module

public import PaperLib.Algebra.NonAssociative.Novikov.Bimodule
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Quadratic Novikov Algebras, Coadjoint Equivariance, and Low-Dimensional Models

This module develops invariant bilinear forms, quadratic Novikov algebras, coadjoint bimodule
equivariance, self-adjoint and skew-adjoint endomorphisms, and an explicit $3$-dimensional
non-associative, non-commutative quadratic Novikov witness over `ℚ`:

1. **Invariant, symmetric, quadratic, and unimodular bilinear forms**
   (`LeftNovikovAlgebra.IsInvariantBilinForm`, `LeftNovikovAlgebra.IsQuadraticBilinForm`,
   `LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm`,
   `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv`): the Hong–Bai–Guo invariance law
   `B (a * b) c = -B b (symmMul a c)`, algebraic closure properties, the automatic
   characteristic-free cyclic identity `B (x * y) z = B x (z * y)`, unimodular Riesz
   isomorphisms `A ≃ₗ[R] Module.Dual R A`, and finite-dimensional Riesz equivalences over fields.
2. **Dong–Hong coadjoint bimodule equivariance and characteristic `≠ 3` rigidity**
   (`LeftNovikovAlgebra.IsInvariantBilinForm.map_mulLeft`,
   `LeftNovikovAlgebra.IsInvariantBilinForm.map_mulRight`,
   `LeftNovikovAlgebra.IsInvariantBilinForm.isBimoduleHom`,
   `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv_isBimoduleHom`,
   `LeftNovikovAlgebra.IsQuadraticBilinForm.isTrivial_of_comm`): equivalence between symmetric
   invariance and coadjoint `IsBimoduleHom`, inverse equivariance identities on `Module.Dual K A`,
   and vanishing of commutative quadratic Novikov products when `3` is not a zero-divisor.
3. **Self-adjoint and skew-adjoint endomorphisms** (`LeftNovikovAlgebra.IsSelfAdjointEnd`,
   `LeftNovikovAlgebra.IsSkewAdjointEnd`): submodule closure, commutator closure of skew-adjoint
   endomorphisms, and dual-pairing symmetry/skew-symmetry characterizations via `toDualEquiv`.
4. **Explicit $3$-dimensional non-associative quadratic Novikov model**
   (`LeftNovikovAlgebra.QuadNovikov3`, `LeftNovikovAlgebra.QuadNovikov3.quadForm3`): a
   characteristic-free `LeftNovikovAlgebra R (QuadNovikov3 R)` of rank `3` equipped with a
   unimodular symmetric invariant bilinear form `quadForm3`, yielding a $3$-dimensional
   non-associative, non-commutative quadratic Novikov witness over `ℚ`.

## Main declarations

- `LeftNovikovAlgebra.IsInvariantBilinForm`, `LeftNovikovAlgebra.isInvariantBilinForm_def`,
  `LeftNovikovAlgebra.isInvariantBilinForm_iff`,
  `LeftNovikovAlgebra.IsInvariantBilinForm.symm_apply_mul_left`,
  `LeftNovikovAlgebra.IsInvariantBilinForm.apply_mul_eq_apply_mul_right`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm`, `LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.B_toDualEquiv_symm_right`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.B_toDualEquiv_symm_left`.
- `LeftNovikovAlgebra.IsInvariantBilinForm.map_mulLeft`,
  `LeftNovikovAlgebra.IsInvariantBilinForm.map_mulRight`,
  `LeftNovikovAlgebra.IsInvariantBilinForm.isBimoduleHom`,
  `LeftNovikovAlgebra.isInvariantBilinForm_iff_isBimoduleHom_of_isSymm`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv_isBimoduleHom`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv_symm_isBimoduleHom`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv_symm_dualRep_mulSymm`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.toDualEquiv_symm_neg_dualRep_mulRight`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.isTrivial_of_comm`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.exists_mul_ne_comm_of_not_isTrivial`,
  `LeftNovikovAlgebra.IsQuadraticBilinForm.not_exists_left_id_of_nontrivial`.
- `LeftNovikovAlgebra.IsSelfAdjointEnd`, `LeftNovikovAlgebra.IsSkewAdjointEnd`,
  `LeftNovikovAlgebra.isSelfAdjointEnd_iff_dual_symm`,
  `LeftNovikovAlgebra.isSkewAdjointEnd_iff_dual_skew`.
- `LeftNovikovAlgebra.QuadNovikov3`, `LeftNovikovAlgebra.QuadNovikov3.basis`,
  `LeftNovikovAlgebra.QuadNovikov3.quadForm3`,
  `LeftNovikovAlgebra.QuadNovikov3.isQuadraticBilinForm_quadForm3`,
  `LeftNovikovAlgebra.QuadNovikov3.isUnimodularQuadraticBilinForm_quadForm3`,
  `LeftNovikovAlgebra.QuadNovikov3.exists_mul_ne_comm`,
  `LeftNovikovAlgebra.QuadNovikov3.exists_mul_assoc_ne`.

## References

* Jianfeng Yu, Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations
  and post-Novikov algebras*, arXiv:2505.20735 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LeftNovikovAlgebra

/-! ### 1. Invariant, symmetric, quadratic, and unimodular bilinear forms -/

section InvariantForm
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Hong–Bai–Guo invariance predicate for an `R`-bilinear form `B` on `A`:
`B (a * b) c = -B b (LeftNovikovRing.symmMul a c)` for all `a b c : A`. -/
def IsInvariantBilinForm (B : LinearMap.BilinForm R A) : Prop :=
  ∀ a b c : A, B (a * b) c = -B b (LeftNovikovRing.symmMul a c)

/-- Definitional unfolding of `LeftNovikovAlgebra.IsInvariantBilinForm`. -/
theorem isInvariantBilinForm_def (B : LinearMap.BilinForm R A) :
    IsInvariantBilinForm B = ∀ a b c : A, B (a * b) c = -B b (LeftNovikovRing.symmMul a c) :=
  rfl

/-- Pointwise characterization of `LeftNovikovAlgebra.IsInvariantBilinForm`. -/
@[simp, grind =]
theorem isInvariantBilinForm_iff {B : LinearMap.BilinForm R A} :
    IsInvariantBilinForm B ↔ ∀ a b c : A, B (a * b) c = -B b (LeftNovikovRing.symmMul a c) :=
  Iff.rfl

/-- The zero bilinear form on `A` is invariant. -/
theorem isInvariantBilinForm_zero : IsInvariantBilinForm (0 : LinearMap.BilinForm R A) := by
  intro a b c; simp

/-- The sum of two invariant bilinear forms on `A` is invariant. -/
theorem IsInvariantBilinForm.add {B C : LinearMap.BilinForm R A} (hB : IsInvariantBilinForm B)
    (hC : IsInvariantBilinForm C) : IsInvariantBilinForm (B + C) := by
  intro a b c
  simp only [LinearMap.BilinForm.add_apply, hB a b c, hC a b c, neg_add]

/-- The negation of an invariant bilinear form on `A` is invariant. -/
theorem IsInvariantBilinForm.neg {B : LinearMap.BilinForm R A} (hB : IsInvariantBilinForm B) :
    IsInvariantBilinForm (-B) := by
  intro a b c
  simp only [LinearMap.BilinForm.neg_apply, hB a b c]

/-- The difference of two invariant bilinear forms on `A` is invariant. -/
theorem IsInvariantBilinForm.sub {B C : LinearMap.BilinForm R A} (hB : IsInvariantBilinForm B)
    (hC : IsInvariantBilinForm C) : IsInvariantBilinForm (B - C) := by
  intro a b c
  simp only [LinearMap.BilinForm.sub_apply, hB a b c, hC a b c, sub_neg_eq_add, neg_sub]
  ring

/-- Any `R`-scalar multiple of an invariant bilinear form on `A` is invariant. -/
theorem IsInvariantBilinForm.smul (r : R) {B : LinearMap.BilinForm R A}
    (hB : IsInvariantBilinForm B) : IsInvariantBilinForm (r • B) := by
  intro a b c
  simp only [LinearMap.smul_apply, smul_eq_mul, hB a b c, mul_neg]

/-- Flipped form of invariance when `B` is symmetric:
`B c (a * b) = -B (LeftNovikovRing.symmMul a c) b`. -/
theorem IsInvariantBilinForm.symm_apply_mul_left {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (hInv : IsInvariantBilinForm B) (a b c : A) :
    B c (a * b) = -B (LeftNovikovRing.symmMul a c) b := by
  rw [hSymm.eq c (a * b), hInv a b c, hSymm.eq b (LeftNovikovRing.symmMul a c)]

/-- **Automatic cyclic identity**: for any symmetric invariant bilinear form `B` on `A` (without
characteristic or invertibility assumptions), `B (x * y) z = B x (z * y)`. -/
theorem IsInvariantBilinForm.apply_mul_eq_apply_mul_right {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (hInv : IsInvariantBilinForm B) (x y z : A) :
    B (x * y) z = B x (z * y) := by
  calc B (x * y) z = -B y (LeftNovikovRing.symmMul x z) := hInv x y z
    _ = -B y (LeftNovikovRing.symmMul z x) := by rw [LeftNovikovRing.symmMul_comm]
    _ = B (z * y) x := (hInv z y x).symm
    _ = B x (z * y) := hSymm.eq (z * y) x

/-- Outer-factor cyclic symmetry `B (x * y) z = B (z * y) x` for any symmetric invariant bilinear
form `B`. -/
theorem IsInvariantBilinForm.apply_mul_comm_outer {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (hInv : IsInvariantBilinForm B) (x y z : A) :
    B (x * y) z = B (z * y) x :=
  (hInv.apply_mul_eq_apply_mul_right hSymm x y z).trans (hSymm.eq x (z * y))
end InvariantForm

section QuadraticForm
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Predicate asserting that `B : LinearMap.BilinForm R A` is nondegenerate, symmetric, and
invariant, making `(A, B)` a quadratic algebra over `R`. -/
def IsQuadraticBilinForm (B : LinearMap.BilinForm R A) : Prop :=
  B.Nondegenerate ∧ B.IsSymm ∧ IsInvariantBilinForm B

/-- Definitional unfolding of `LeftNovikovAlgebra.IsQuadraticBilinForm`. -/
theorem isQuadraticBilinForm_def (B : LinearMap.BilinForm R A) :
    IsQuadraticBilinForm B = (B.Nondegenerate ∧ B.IsSymm ∧ IsInvariantBilinForm B) := rfl

/-- Equivalence characterizing `LeftNovikovAlgebra.IsQuadraticBilinForm`. -/
@[simp, grind =]
theorem isQuadraticBilinForm_iff {B : LinearMap.BilinForm R A} :
    IsQuadraticBilinForm B ↔ B.Nondegenerate ∧ B.IsSymm ∧ IsInvariantBilinForm B := Iff.rfl

/-- Nondegeneracy extracted from `IsQuadraticBilinForm`. -/
theorem IsQuadraticBilinForm.nondegenerate {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) : B.Nondegenerate := hB.1

/-- Symmetry extracted from `IsQuadraticBilinForm`. -/
theorem IsQuadraticBilinForm.isSymm {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) : B.IsSymm := hB.2.1

/-- Invariance extracted from `IsQuadraticBilinForm`. -/
theorem IsQuadraticBilinForm.isInvariant {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) : IsInvariantBilinForm B := hB.2.2

/-- Negating a quadratic bilinear form yields a quadratic bilinear form. -/
theorem IsQuadraticBilinForm.neg {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) : IsQuadraticBilinForm (-B) := by
  refine ⟨⟨fun x hx ↦ hB.nondegenerate.1 x fun y ↦ ?_,
      fun y hy ↦ hB.nondegenerate.2 y fun x ↦ ?_⟩, hB.isSymm.neg, hB.isInvariant.neg⟩
  · simpa using neg_eq_zero.mp (hx y)
  · simpa using neg_eq_zero.mp (hy x)

/-- Scaling a quadratic bilinear form by a unit `u : Rˣ` yields a quadratic bilinear form. -/
theorem IsQuadraticBilinForm.smul_unit (u : Rˣ) {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) : IsQuadraticBilinForm ((u : R) • B) := by
  refine ⟨⟨fun x hx ↦ hB.nondegenerate.1 x fun y ↦ ?_,
      fun y hy ↦ hB.nondegenerate.2 y fun x ↦ ?_⟩, hB.isSymm.smul (u : R),
      hB.isInvariant.smul (u : R)⟩
  · have hxy := congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) (hx y)
    simpa [mul_left_comm, Units.inv_mul] using hxy
  · have hxy := congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) (hy x)
    simpa [mul_left_comm, Units.inv_mul] using hxy

/-- On any nontrivial module `A`, the zero bilinear form is not quadratic. -/
theorem not_isQuadraticBilinForm_zero [Nontrivial A] :
    ¬ IsQuadraticBilinForm (0 : LinearMap.BilinForm R A) :=
  fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R A h.nondegenerate
end QuadraticForm

section UnimodularForm
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Stronger unimodular (self-dual) form predicate over an arbitrary commutative ring `R`: the
Riesz map `B : A →ₗ[R] Module.Dual R A` is bijective, symmetric, and invariant. -/
def IsUnimodularQuadraticBilinForm (B : LinearMap.BilinForm R A) : Prop :=
  Function.Bijective B ∧ B.IsSymm ∧ IsInvariantBilinForm B

/-- Definitional unfolding of `LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm`. -/
theorem isUnimodularQuadraticBilinForm_def (B : LinearMap.BilinForm R A) :
    IsUnimodularQuadraticBilinForm B =
      (Function.Bijective B ∧ B.IsSymm ∧ IsInvariantBilinForm B) := rfl

/-- Equivalence characterizing `LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm`. -/
@[simp, grind =]
theorem isUnimodularQuadraticBilinForm_iff {B : LinearMap.BilinForm R A} :
    IsUnimodularQuadraticBilinForm B ↔
      Function.Bijective B ∧ B.IsSymm ∧ IsInvariantBilinForm B := Iff.rfl

/-- Bijectivity of `B : A →ₗ[R] Module.Dual R A` extracted from
`IsUnimodularQuadraticBilinForm`. -/
theorem IsUnimodularQuadraticBilinForm.bijective {B : LinearMap.BilinForm R A}
    (hB : IsUnimodularQuadraticBilinForm B) : Function.Bijective B := hB.1

/-- Symmetry extracted from `IsUnimodularQuadraticBilinForm`. -/
theorem IsUnimodularQuadraticBilinForm.isSymm {B : LinearMap.BilinForm R A}
    (hB : IsUnimodularQuadraticBilinForm B) : B.IsSymm := hB.2.1

/-- Invariance extracted from `IsUnimodularQuadraticBilinForm`. -/
theorem IsUnimodularQuadraticBilinForm.isInvariant {B : LinearMap.BilinForm R A}
    (hB : IsUnimodularQuadraticBilinForm B) : IsInvariantBilinForm B := hB.2.2

/-- Every unimodular symmetric invariant bilinear form is nondegenerate. -/
theorem IsUnimodularQuadraticBilinForm.nondegenerate {B : LinearMap.BilinForm R A}
    (hB : IsUnimodularQuadraticBilinForm B) : B.Nondegenerate :=
  ⟨fun _ hx ↦ hB.bijective.1 (LinearMap.ext (fun y ↦ hx y) |>.trans B.map_zero.symm),
   fun _ hy ↦ hB.bijective.1 (LinearMap.ext (fun x ↦
     (hB.isSymm.eq _ x).trans (hy x)) |>.trans B.map_zero.symm)⟩

/-- Weakening a unimodular quadratic bilinear form over `R` to `IsQuadraticBilinForm`. -/
theorem IsUnimodularQuadraticBilinForm.toIsQuadraticBilinForm {B : LinearMap.BilinForm R A}
    (hB : IsUnimodularQuadraticBilinForm B) : IsQuadraticBilinForm B :=
  ⟨hB.nondegenerate, hB.isSymm, hB.isInvariant⟩

/-- Constructs `IsUnimodularQuadraticBilinForm B` from any linear equivalence
`φ : A ≃ₗ[R] Module.Dual R A` satisfying `φ.toLinearMap = B`, symmetry, and invariance. -/
theorem IsUnimodularQuadraticBilinForm.of_linearEquiv {B : LinearMap.BilinForm R A}
    (φ : A ≃ₗ[R] Module.Dual R A) (hφ : φ.toLinearMap = B) (hSymm : B.IsSymm)
    (hInv : IsInvariantBilinForm B) : IsUnimodularQuadraticBilinForm B :=
  ⟨hφ ▸ φ.bijective, hSymm, hInv⟩

namespace IsUnimodularQuadraticBilinForm
variable {B : LinearMap.BilinForm R A} (hB : IsUnimodularQuadraticBilinForm B)

/-- Canonical `R`-linear Riesz isomorphism `A ≃ₗ[R] Module.Dual R A` induced by a unimodular
quadratic bilinear form `B` over an arbitrary commutative ring `R`. -/
noncomputable def toDualEquiv : A ≃ₗ[R] Module.Dual R A :=
  LinearEquiv.ofBijective B hB.bijective

/-- Pointwise evaluation of `IsUnimodularQuadraticBilinForm.toDualEquiv`. -/
@[simp, grind =]
theorem toDualEquiv_apply (a b : A) : hB.toDualEquiv a b = B a b := rfl

/-- The underlying `R`-linear map of `IsUnimodularQuadraticBilinForm.toDualEquiv` is `B`. -/
@[simp]
theorem toDualEquiv_toLinearMap : hB.toDualEquiv.toLinearMap = B := rfl

/-- Left inverse pairing identity `B (hB.toDualEquiv.symm f) a = f a` for a unimodular quadratic
bilinear form. -/
@[simp]
theorem B_toDualEquiv_symm_left (f : Module.Dual R A) (a : A) :
    B (hB.toDualEquiv.symm f) a = f a := by
  change hB.toDualEquiv (hB.toDualEquiv.symm f) a = f a
  simp

/-- Right inverse pairing identity `B a (hB.toDualEquiv.symm f) = f a` for a unimodular quadratic
bilinear form. -/
@[simp]
theorem B_toDualEquiv_symm_right (a : A) (f : Module.Dual R A) :
    B a (hB.toDualEquiv.symm f) = f a := by
  rw [hB.isSymm.eq, hB.B_toDualEquiv_symm_left]
end IsUnimodularQuadraticBilinForm
end UnimodularForm

section FieldDualEquiv
namespace IsQuadraticBilinForm
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
  {B : LinearMap.BilinForm K A}

/-- Over a finite-dimensional vector space `A` over a field `K`, a quadratic bilinear form
induces a bijective Riesz map `B : A →ₗ[K] Module.Dual K A`. -/
theorem bijective (hB : IsQuadraticBilinForm B) : Function.Bijective B := by
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hB.nondegenerate)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- Every quadratic bilinear form on a finite-dimensional `K`-algebra is unimodular. -/
theorem isUnimodular (hB : IsQuadraticBilinForm B) : IsUnimodularQuadraticBilinForm B :=
  ⟨hB.bijective, hB.isSymm, hB.isInvariant⟩

/-- Canonical `K`-linear Riesz isomorphism `A ≃ₗ[K] Module.Dual K A` associated to a quadratic
bilinear form on a finite-dimensional `K`-algebra. -/
noncomputable def toDualEquiv (hB : IsQuadraticBilinForm B) : A ≃ₗ[K] Module.Dual K A :=
  LinearEquiv.ofBijective B hB.bijective

/-- Pointwise evaluation `hB.toDualEquiv a b = B a b` (definitional). -/
@[simp, grind =]
theorem toDualEquiv_apply (hB : IsQuadraticBilinForm B) (a b : A) :
    hB.toDualEquiv a b = B a b := rfl

/-- The underlying `K`-linear map of `hB.toDualEquiv` is `B` (definitional). -/
@[simp]
theorem toDualEquiv_toLinearMap (hB : IsQuadraticBilinForm B) :
    hB.toDualEquiv.toLinearMap = B := rfl

/-- Left inverse pairing identity `B (hB.toDualEquiv.symm f) a = f a`. -/
@[simp]
theorem B_toDualEquiv_symm_left (hB : IsQuadraticBilinForm B) (f : Module.Dual K A) (a : A) :
    B (hB.toDualEquiv.symm f) a = f a := by
  change hB.toDualEquiv (hB.toDualEquiv.symm f) a = f a
  simp

/-- Right inverse pairing identity `B a (hB.toDualEquiv.symm f) = f a`. -/
@[simp]
theorem B_toDualEquiv_symm_right (hB : IsQuadraticBilinForm B) (a : A) (f : Module.Dual K A) :
    B a (hB.toDualEquiv.symm f) = f a := by
  rw [hB.isSymm.eq, hB.B_toDualEquiv_symm_left]
end IsQuadraticBilinForm
end FieldDualEquiv

/-! ### 2. Dong–Hong coadjoint bimodule equivariance and characteristic `≠ 3` rigidity -/

section DongHongEquivariance
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Left-action coadjoint equivariance `B (mulLeft R x y) = dualRep (mulSymm R) x (B y)` for
every invariant bilinear form `B`. -/
theorem IsInvariantBilinForm.map_mulLeft {B : LinearMap.BilinForm R A}
    (hInv : IsInvariantBilinForm B) (x y : A) :
    B (mulLeft R x y) = dualRep (mulSymm R) x (B y) := by
  ext z
  change B (x * y) z = dualRep (mulSymm R) x (B y) z
  rw [dualRep_apply, mulSymm_apply_eq_symmMul, hInv x y z]

/-- Right-action coadjoint equivariance `B (mulRight R y x) = (-dualRep (mulRight R)) y (B x)`
for every symmetric invariant bilinear form `B`. -/
theorem IsInvariantBilinForm.map_mulRight {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (hInv : IsInvariantBilinForm B) (y x : A) :
    B (mulRight R y x) = (-dualRep (mulRight R)) y (B x) := by
  ext z
  change B (x * y) z = (-dualRep (mulRight R)) y (B x) z
  simp only [LinearMap.neg_apply, dualRep_apply, neg_neg]
  change B (x * y) z = B x (z * y)
  exact hInv.apply_mul_eq_apply_mul_right hSymm x y z

/-- **Dong–Hong coadjoint bimodule homomorphism**: for any symmetric invariant bilinear form `B`
on `A`, the Riesz map `B : A →ₗ[R] Module.Dual R A` is an `A`-bimodule homomorphism from the
regular bimodule `(mulLeft R, mulRight R)` to the coadjoint bimodule
`(dualRep (mulSymm R), -dualRep (mulRight R))`. -/
theorem IsInvariantBilinForm.isBimoduleHom {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (hInv : IsInvariantBilinForm B) :
    IsBimoduleHom (mulLeft R) (mulRight R) (dualRep (mulSymm R)) (-dualRep (mulRight R)) B :=
  ⟨hInv.map_mulLeft, hInv.map_mulRight hSymm⟩

/-- An `R`-bilinear form `B` is invariant if and only if its Riesz map intertwines `mulLeft R`
with `dualRep (mulSymm R)`. -/
theorem isInvariantBilinForm_iff_map_mulLeft {B : LinearMap.BilinForm R A} :
    IsInvariantBilinForm B ↔ ∀ x y : A, B (mulLeft R x y) = dualRep (mulSymm R) x (B y) := by
  refine ⟨fun h ↦ h.map_mulLeft, fun h a b c ↦ ?_⟩
  have h1 := LinearMap.congr_fun (h a b) c
  change B (a * b) c = dualRep (mulSymm R) a (B b) c at h1
  rwa [dualRep_apply, mulSymm_apply_eq_symmMul] at h1

/-- **Dong–Hong equivalence**: a symmetric bilinear form `B` is invariant if and only if `B` is
a bimodule homomorphism `(A, mulLeft R, mulRight R) → (A^*, dualRep (mulSymm R),
-dualRep (mulRight R))`. -/
theorem isInvariantBilinForm_iff_isBimoduleHom_of_isSymm {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) :
    IsInvariantBilinForm B ↔
      IsBimoduleHom (mulLeft R) (mulRight R) (dualRep (mulSymm R)) (-dualRep (mulRight R)) B :=
  ⟨fun hInv ↦ hInv.isBimoduleHom hSymm,
   fun hHom ↦ isInvariantBilinForm_iff_map_mulLeft.mpr hHom.map_lA⟩

/-- Any `R`-linear equivalence `φ : A ≃ₗ[R] Module.Dual R A` representing a symmetric invariant
bilinear form `B` (`φ.toLinearMap = B`) is a bimodule homomorphism from `(mulLeft R, mulRight R)`
to `(dualRep (mulSymm R), -dualRep (mulRight R))`. -/
theorem isBimoduleHom_of_linearEquiv_toLinearMap {B : LinearMap.BilinForm R A}
    {φ : A ≃ₗ[R] Module.Dual R A} (hφ : φ.toLinearMap = B) (hSymm : B.IsSymm)
    (hInv : IsInvariantBilinForm B) :
    IsBimoduleHom (mulLeft R) (mulRight R) (dualRep (mulSymm R)) (-dualRep (mulRight R))
      φ.toLinearMap :=
  hφ.symm ▸ hInv.isBimoduleHom hSymm

/-- The inverse `φ.symm` of any `R`-linear equivalence `φ : A ≃ₗ[R] Module.Dual R A` representing
a symmetric invariant bilinear form `B` is a bimodule homomorphism from the coadjoint bimodule
back to `(mulLeft R, mulRight R)`. -/
theorem symm_isBimoduleHom_of_linearEquiv_toLinearMap {B : LinearMap.BilinForm R A}
    {φ : A ≃ₗ[R] Module.Dual R A} (hφ : φ.toLinearMap = B) (hSymm : B.IsSymm)
    (hInv : IsInvariantBilinForm B) :
    IsBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R)) (mulLeft R) (mulRight R)
      φ.symm.toLinearMap :=
  (isBimoduleHom_of_linearEquiv_toLinearMap hφ hSymm hInv).symm

/-- Inverse left coadjoint equivariance `φ.symm (dualRep (mulSymm R) x f) = x * φ.symm f`
for any `R`-linear equivalence `φ : A ≃ₗ[R] Module.Dual R A` representing a symmetric invariant
form `B`. -/
theorem symm_dualRep_mulSymm_of_linearEquiv {B : LinearMap.BilinForm R A}
    {φ : A ≃ₗ[R] Module.Dual R A} (hφ : φ.toLinearMap = B) (hSymm : B.IsSymm)
    (hInv : IsInvariantBilinForm B) (x : A) (f : Module.Dual R A) :
    φ.symm (dualRep (mulSymm R) x f) = x * φ.symm f :=
  (symm_isBimoduleHom_of_linearEquiv_toLinearMap hφ hSymm hInv).map_lA x f

/-- Inverse right coadjoint equivariance
`φ.symm ((-dualRep (mulRight R)) y f) = φ.symm f * y` for any `R`-linear equivalence
`φ : A ≃ₗ[R] Module.Dual R A` representing a symmetric invariant form `B`. -/
theorem symm_neg_dualRep_mulRight_of_linearEquiv {B : LinearMap.BilinForm R A}
    {φ : A ≃ₗ[R] Module.Dual R A} (hφ : φ.toLinearMap = B) (hSymm : B.IsSymm)
    (hInv : IsInvariantBilinForm B) (y : A) (f : Module.Dual R A) :
    φ.symm ((-dualRep (mulRight R)) y f) = φ.symm f * y :=
  (symm_isBimoduleHom_of_linearEquiv_toLinearMap hφ hSymm hInv).map_rA y f

namespace IsUnimodularQuadraticBilinForm
variable {B : LinearMap.BilinForm R A} (hB : IsUnimodularQuadraticBilinForm B)

/-- Forward coadjoint bimodule equivariance for `IsUnimodularQuadraticBilinForm.toDualEquiv`. -/
theorem toDualEquiv_isBimoduleHom :
    IsBimoduleHom (mulLeft R) (mulRight R) (dualRep (mulSymm R)) (-dualRep (mulRight R))
      hB.toDualEquiv.toLinearMap :=
  hB.isInvariant.isBimoduleHom hB.isSymm

/-- Inverse coadjoint bimodule equivariance for `IsUnimodularQuadraticBilinForm.toDualEquiv.symm`.
-/
theorem toDualEquiv_symm_isBimoduleHom :
    IsBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R)) (mulLeft R) (mulRight R)
      hB.toDualEquiv.symm.toLinearMap :=
  hB.toDualEquiv_isBimoduleHom.symm

/-- Rewriting `hB.toDualEquiv.symm (dualRep (mulSymm R) x f)` to `x * hB.toDualEquiv.symm f`. -/
@[simp]
theorem toDualEquiv_symm_dualRep_mulSymm (x : A) (f : Module.Dual R A) :
    hB.toDualEquiv.symm (dualRep (mulSymm R) x f) = x * hB.toDualEquiv.symm f :=
  hB.toDualEquiv_symm_isBimoduleHom.map_lA x f

/-- Rewriting `hB.toDualEquiv.symm (dualRep (mulRight R) y f)` to `-(hB.toDualEquiv.symm f * y)`.
-/
@[simp]
theorem toDualEquiv_symm_dualRep_mulRight (y : A) (f : Module.Dual R A) :
    hB.toDualEquiv.symm (dualRep (mulRight R) y f) = -(hB.toDualEquiv.symm f * y) := by
  have h := hB.toDualEquiv_symm_isBimoduleHom.map_rA y f
  change hB.toDualEquiv.symm (-(dualRep (mulRight R) y f)) = hB.toDualEquiv.symm f * y at h
  rw [map_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- Rewriting `hB.toDualEquiv.symm ((-dualRep (mulRight R)) y f)` to
`hB.toDualEquiv.symm f * y`. -/
theorem toDualEquiv_symm_neg_dualRep_mulRight (y : A) (f : Module.Dual R A) :
    hB.toDualEquiv.symm ((-dualRep (mulRight R)) y f) = hB.toDualEquiv.symm f * y :=
  hB.toDualEquiv_symm_isBimoduleHom.map_rA y f
end IsUnimodularQuadraticBilinForm
end DongHongEquivariance

section FieldEquivariance
namespace IsQuadraticBilinForm
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [FiniteDimensional K A]
  {B : LinearMap.BilinForm K A}

/-- Forward Dong–Hong coadjoint bimodule isomorphism for `hB.toDualEquiv`. -/
theorem toDualEquiv_isBimoduleHom (hB : IsQuadraticBilinForm B) :
    IsBimoduleHom (mulLeft K) (mulRight K) (dualRep (mulSymm K)) (-dualRep (mulRight K))
      hB.toDualEquiv.toLinearMap :=
  hB.isInvariant.isBimoduleHom hB.isSymm

/-- Inverse Dong–Hong coadjoint bimodule isomorphism for `hB.toDualEquiv.symm`. -/
theorem toDualEquiv_symm_isBimoduleHom (hB : IsQuadraticBilinForm B) :
    IsBimoduleHom (dualRep (mulSymm K)) (-dualRep (mulRight K)) (mulLeft K) (mulRight K)
      hB.toDualEquiv.symm.toLinearMap :=
  hB.toDualEquiv_isBimoduleHom.symm

/-- Rewriting `hB.toDualEquiv.symm (dualRep (mulSymm K) x f)` to `x * hB.toDualEquiv.symm f`. -/
@[simp]
theorem toDualEquiv_symm_dualRep_mulSymm (hB : IsQuadraticBilinForm B) (x : A)
    (f : Module.Dual K A) :
    hB.toDualEquiv.symm (dualRep (mulSymm K) x f) = x * hB.toDualEquiv.symm f :=
  hB.toDualEquiv_symm_isBimoduleHom.map_lA x f

/-- Rewriting `hB.toDualEquiv.symm (dualRep (mulRight K) y f)` to `-(hB.toDualEquiv.symm f * y)`.
-/
@[simp]
theorem toDualEquiv_symm_dualRep_mulRight (hB : IsQuadraticBilinForm B) (y : A)
    (f : Module.Dual K A) :
    hB.toDualEquiv.symm (dualRep (mulRight K) y f) = -(hB.toDualEquiv.symm f * y) := by
  have h := hB.toDualEquiv_symm_isBimoduleHom.map_rA y f
  change hB.toDualEquiv.symm (-(dualRep (mulRight K) y f)) = hB.toDualEquiv.symm f * y at h
  rw [map_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- Rewriting `hB.toDualEquiv.symm ((-dualRep (mulRight K)) y f)` to
`hB.toDualEquiv.symm f * y`. -/
theorem toDualEquiv_symm_neg_dualRep_mulRight (hB : IsQuadraticBilinForm B) (y : A)
    (f : Module.Dual K A) :
    hB.toDualEquiv.symm ((-dualRep (mulRight K)) y f) = hB.toDualEquiv.symm f * y :=
  hB.toDualEquiv_symm_isBimoduleHom.map_rA y f
end IsQuadraticBilinForm
end FieldEquivariance

section CharNotThreeRigidity
/-- When `3` is not a zero-divisor in `R`, every commutative `R`-algebra admitting a quadratic
bilinear form `B` has trivial multiplication (`LeftNovikovRing.IsTrivial A`). -/
theorem IsQuadraticBilinForm.isTrivial_of_comm {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] {B : LinearMap.BilinForm R A}
    (hB : IsQuadraticBilinForm B) (h3 : ∀ r : R, 3 * r = 0 → r = 0)
    (hcomm : ∀ x y : A, x * y = y * x) : LeftNovikovRing.IsTrivial A := by
  intro x y
  apply hB.nondegenerate.1 (x * y)
  intro z
  have hcyc : B (x * y) z = B y (x * z) := by
    calc B (x * y) z = B (y * x) z := by rw [hcomm x y]
      _ = B y (z * x) := hB.isInvariant.apply_mul_eq_apply_mul_right hB.isSymm y x z
      _ = B y (x * z) := by rw [hcomm z x]
  have hinv : B (x * y) z = -(B y (x * z) + B y (x * z)) := by
    calc B (x * y) z = -B y (LeftNovikovRing.symmMul x z) := hB.isInvariant x y z
      _ = -B y (x * z + z * x) := by rw [LeftNovikovRing.symmMul_def]
      _ = -B y (x * z + x * z) := by rw [hcomm z x]
      _ = -(B y (x * z) + B y (x * z)) := by rw [map_add]
  have hzero : 3 * B (x * y) z = 0 := by
    rw [← hcyc] at hinv
    calc 3 * B (x * y) z = B (x * y) z + (B (x * y) z + B (x * y) z) := by ring
      _ = B (x * y) z + -B (x * y) z := by rw [← neg_eq_iff_eq_neg.mp hinv.symm]
      _ = 0 := add_neg_cancel _
  exact h3 (B (x * y) z) hzero

/-- Over a field `K` with `(3 : K) ≠ 0`, any non-trivial algebra admitting a quadratic bilinear
form is non-commutative. -/
theorem IsQuadraticBilinForm.exists_mul_ne_comm_of_not_isTrivial {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (h3 : (3 : K) ≠ 0) (htriv : ¬ LeftNovikovRing.IsTrivial A) :
    ∃ x y : A, x * y ≠ y * x := by
  by_contra hcomm
  push Not at hcomm
  exact htriv (hB.isTrivial_of_comm (fun r hr ↦ (mul_eq_zero.mp hr).resolve_left h3) hcomm)

/-- Over a field `K` with `(3 : K) ≠ 0`, no nontrivial left Novikov `K`-algebra admitting a
quadratic bilinear form has a left multiplicative identity. -/
theorem IsQuadraticBilinForm.not_exists_left_id_of_nontrivial {K A : Type*} [Field K]
    [LeftNovikovRing A] [Module K A] [Nontrivial A] {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (h3 : (3 : K) ≠ 0) :
    ¬ ∃ e : A, ∀ x : A, e * x = x := by
  rintro ⟨e, he⟩
  have htriv : LeftNovikovRing.IsTrivial A :=
    hB.isTrivial_of_comm (fun r hr ↦ (mul_eq_zero.mp hr).resolve_left h3)
      (LeftNovikovRing.mul_comm_of_left_id he)
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx ((he x).symm.trans (htriv e x))
end CharNotThreeRigidity

/-! ### 3. Self-adjoint and skew-adjoint endomorphisms -/

section AdjointEnds
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate asserting that `T : Module.End R A` is self-adjoint with respect to `B`:
`B (T a) b = B a (T b)` for all `a b : A`. -/
def IsSelfAdjointEnd (B : LinearMap.BilinForm R A) (T : Module.End R A) : Prop :=
  ∀ a b : A, B (T a) b = B a (T b)

/-- Definitional unfolding of `LeftNovikovAlgebra.IsSelfAdjointEnd`. -/
theorem isSelfAdjointEnd_def (B : LinearMap.BilinForm R A) (T : Module.End R A) :
    IsSelfAdjointEnd B T = ∀ a b : A, B (T a) b = B a (T b) := rfl

/-- Pointwise characterization of `LeftNovikovAlgebra.IsSelfAdjointEnd`. -/
@[simp, grind =]
theorem isSelfAdjointEnd_iff {B : LinearMap.BilinForm R A} {T : Module.End R A} :
    IsSelfAdjointEnd B T ↔ ∀ a b : A, B (T a) b = B a (T b) := Iff.rfl

/-- The identity endomorphism is self-adjoint with respect to every bilinear form `B`. -/
theorem isSelfAdjointEnd_id (B : LinearMap.BilinForm R A) :
    IsSelfAdjointEnd B (LinearMap.id : Module.End R A) :=
  fun _ _ ↦ rfl

/-- The zero endomorphism is self-adjoint with respect to every bilinear form `B`. -/
theorem isSelfAdjointEnd_zero (B : LinearMap.BilinForm R A) :
    IsSelfAdjointEnd B (0 : Module.End R A) :=
  fun a b ↦ by simp

/-- Sums of self-adjoint endomorphisms with respect to `B` are self-adjoint. -/
theorem IsSelfAdjointEnd.add {B : LinearMap.BilinForm R A} {T S : Module.End R A}
    (hT : IsSelfAdjointEnd B T) (hS : IsSelfAdjointEnd B S) :
    IsSelfAdjointEnd B (T + S) := by
  intro a b
  simp only [LinearMap.add_apply, map_add, hT a b, hS a b]

/-- Negations of self-adjoint endomorphisms with respect to `B` are self-adjoint. -/
theorem IsSelfAdjointEnd.neg {B : LinearMap.BilinForm R A} {T : Module.End R A}
    (hT : IsSelfAdjointEnd B T) : IsSelfAdjointEnd B (-T) := by
  intro a b
  simp only [LinearMap.neg_apply, map_neg, hT a b]

/-- Differences of self-adjoint endomorphisms with respect to `B` are self-adjoint. -/
theorem IsSelfAdjointEnd.sub {B : LinearMap.BilinForm R A} {T S : Module.End R A}
    (hT : IsSelfAdjointEnd B T) (hS : IsSelfAdjointEnd B S) :
    IsSelfAdjointEnd B (T - S) := by
  intro a b
  simp only [LinearMap.sub_apply, map_sub, hT a b, hS a b]

/-- Scalar multiples of self-adjoint endomorphisms with respect to `B` are self-adjoint. -/
theorem IsSelfAdjointEnd.smul (r : R) {B : LinearMap.BilinForm R A} {T : Module.End R A}
    (hT : IsSelfAdjointEnd B T) : IsSelfAdjointEnd B (r • T) := by
  intro a b
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hT a b]

/-- Predicate asserting that `T : Module.End R A` is skew-adjoint with respect to `B`:
`B (T a) b = -B a (T b)` for all `a b : A`. -/
def IsSkewAdjointEnd (B : LinearMap.BilinForm R A) (T : Module.End R A) : Prop :=
  ∀ a b : A, B (T a) b = -B a (T b)

/-- Definitional unfolding of `LeftNovikovAlgebra.IsSkewAdjointEnd`. -/
theorem isSkewAdjointEnd_def (B : LinearMap.BilinForm R A) (T : Module.End R A) :
    IsSkewAdjointEnd B T = ∀ a b : A, B (T a) b = -B a (T b) := rfl

/-- Pointwise characterization of `LeftNovikovAlgebra.IsSkewAdjointEnd`. -/
@[simp, grind =]
theorem isSkewAdjointEnd_iff {B : LinearMap.BilinForm R A} {T : Module.End R A} :
    IsSkewAdjointEnd B T ↔ ∀ a b : A, B (T a) b = -B a (T b) := Iff.rfl

/-- The zero endomorphism is skew-adjoint with respect to every bilinear form `B`. -/
theorem isSkewAdjointEnd_zero (B : LinearMap.BilinForm R A) :
    IsSkewAdjointEnd B (0 : Module.End R A) :=
  fun a b ↦ by simp

/-- Sums of skew-adjoint endomorphisms with respect to `B` are skew-adjoint. -/
theorem IsSkewAdjointEnd.add {B : LinearMap.BilinForm R A} {T S : Module.End R A}
    (hT : IsSkewAdjointEnd B T) (hS : IsSkewAdjointEnd B S) :
    IsSkewAdjointEnd B (T + S) := by
  intro a b
  simp only [LinearMap.add_apply, map_add, hT a b, hS a b, neg_add]

/-- Negations of skew-adjoint endomorphisms with respect to `B` are skew-adjoint. -/
theorem IsSkewAdjointEnd.neg {B : LinearMap.BilinForm R A} {T : Module.End R A}
    (hT : IsSkewAdjointEnd B T) : IsSkewAdjointEnd B (-T) := by
  intro a b
  simp only [LinearMap.neg_apply, map_neg, hT a b]

/-- Differences of skew-adjoint endomorphisms with respect to `B` are skew-adjoint. -/
theorem IsSkewAdjointEnd.sub {B : LinearMap.BilinForm R A} {T S : Module.End R A}
    (hT : IsSkewAdjointEnd B T) (hS : IsSkewAdjointEnd B S) :
    IsSkewAdjointEnd B (T - S) := by
  intro a b
  simp only [LinearMap.sub_apply, map_sub, hT a b, hS a b]
  ring

/-- Scalar multiples of skew-adjoint endomorphisms with respect to `B` are skew-adjoint. -/
theorem IsSkewAdjointEnd.smul (r : R) {B : LinearMap.BilinForm R A} {T : Module.End R A}
    (hT : IsSkewAdjointEnd B T) : IsSkewAdjointEnd B (r • T) := by
  intro a b
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hT a b, mul_neg]

/-- The commutator `T ∘ₗ S - S ∘ₗ T` of two skew-adjoint endomorphisms is skew-adjoint. -/
theorem IsSkewAdjointEnd.commutator {B : LinearMap.BilinForm R A} {T S : Module.End R A}
    (hT : IsSkewAdjointEnd B T) (hS : IsSkewAdjointEnd B S) :
    IsSkewAdjointEnd B (T.comp S - S.comp T) := by
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [hT (S a) b, hS a (T b), hS (T a) b, hT a (S b)]
  ring

/-- Dual-pairing characterization of self-adjoint endomorphisms with respect to a symmetric
bilinear form `B` represented by an `R`-linear equivalence `φ : A ≃ₗ[R] Module.Dual R A`. -/
theorem isSelfAdjointEnd_iff_dual_symm_of_linearEquiv {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (φ : A ≃ₗ[R] Module.Dual R A) (hφ : φ.toLinearMap = B)
    (T : Module.End R A) :
    IsSelfAdjointEnd B T ↔
      ∀ f g : Module.Dual R A, g (T (φ.symm f)) = f (T (φ.symm g)) := by
  have heval (h : Module.Dual R A) (x : A) : B (φ.symm h) x = h x := by
    calc B (φ.symm h) x = φ.toLinearMap (φ.symm h) x := by rw [hφ]
      _ = h x := by simp
  constructor
  · intro hT f g
    calc g (T (φ.symm f)) = B (φ.symm g) (T (φ.symm f)) := (heval g _).symm
      _ = B (T (φ.symm f)) (φ.symm g) := hSymm.eq _ _
      _ = B (φ.symm f) (T (φ.symm g)) := hT _ _
      _ = f (T (φ.symm g)) := heval f _
  · intro h a b
    have h1 := h (φ a) (φ b)
    simp only [LinearEquiv.symm_apply_apply] at h1
    have hL : φ b (T a) = B b (T a) := by rw [← hφ]; rfl
    have hR : φ a (T b) = B a (T b) := by rw [← hφ]; rfl
    rw [hL, hR, hSymm.eq b (T a)] at h1
    exact h1

/-- Dual-pairing characterization of skew-adjoint endomorphisms with respect to a symmetric
bilinear form `B` represented by an `R`-linear equivalence `φ : A ≃ₗ[R] Module.Dual R A`. -/
theorem isSkewAdjointEnd_iff_dual_skew_of_linearEquiv {B : LinearMap.BilinForm R A}
    (hSymm : B.IsSymm) (φ : A ≃ₗ[R] Module.Dual R A) (hφ : φ.toLinearMap = B)
    (T : Module.End R A) :
    IsSkewAdjointEnd B T ↔
      ∀ f g : Module.Dual R A, g (T (φ.symm f)) = -f (T (φ.symm g)) := by
  have heval (h : Module.Dual R A) (x : A) : B (φ.symm h) x = h x := by
    calc B (φ.symm h) x = φ.toLinearMap (φ.symm h) x := by rw [hφ]
      _ = h x := by simp
  constructor
  · intro hT f g
    calc g (T (φ.symm f)) = B (φ.symm g) (T (φ.symm f)) := (heval g _).symm
      _ = B (T (φ.symm f)) (φ.symm g) := hSymm.eq _ _
      _ = -B (φ.symm f) (T (φ.symm g)) := hT _ _
      _ = -f (T (φ.symm g)) := by rw [heval f]
  · intro h a b
    have h1 := h (φ a) (φ b)
    simp only [LinearEquiv.symm_apply_apply] at h1
    have hL : φ b (T a) = B b (T a) := by rw [← hφ]; rfl
    have hR : φ a (T b) = B a (T b) := by rw [← hφ]; rfl
    rw [hL, hR, hSymm.eq b (T a)] at h1
    exact h1
end AdjointEnds

section FieldAdjointEnds
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]

/-- Dual-pairing symmetry characterization of `IsSelfAdjointEnd` via `hB.toDualEquiv`. -/
theorem isSelfAdjointEnd_iff_dual_symm {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) :
    IsSelfAdjointEnd B T ↔
      ∀ f g : Module.Dual K A, g (T (hB.toDualEquiv.symm f)) = f (T (hB.toDualEquiv.symm g)) :=
  isSelfAdjointEnd_iff_dual_symm_of_linearEquiv hB.isSymm hB.toDualEquiv
    hB.toDualEquiv_toLinearMap T

/-- Dual-pairing skew-symmetry characterization of `IsSkewAdjointEnd` via `hB.toDualEquiv`. -/
theorem isSkewAdjointEnd_iff_dual_skew {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) :
    IsSkewAdjointEnd B T ↔
      ∀ f g : Module.Dual K A,
        g (T (hB.toDualEquiv.symm f)) = -f (T (hB.toDualEquiv.symm g)) :=
  isSkewAdjointEnd_iff_dual_skew_of_linearEquiv hB.isSymm hB.toDualEquiv
    hB.toDualEquiv_toLinearMap T
end FieldAdjointEnds

/-! ### 4. Three-dimensional non-associative quadratic Novikov witness -/

/-- Explicit $3$-dimensional quadratic left Novikov `R`-algebra with multiplication
`(a₁, a₂, a₃) * (b₁, b₂, b₃) = (0, a₁ b₁, -2 a₁ b₂ + a₂ b₁)` and invariant symmetric form
`B a b = a₁ b₃ + a₂ b₂ + a₃ b₁`. -/
@[ext]
structure QuadNovikov3 (R : Type*) where
  /-- First coordinate in `QuadNovikov3 R`. -/
  x₁ : R
  /-- Second coordinate in `QuadNovikov3 R`. -/
  x₂ : R
  /-- Third coordinate in `QuadNovikov3 R`. -/
  x₃ : R

namespace QuadNovikov3

section Linear
variable {R : Type*} [CommRing R]

/-- Zero element `(0, 0, 0)` of `QuadNovikov3 R`. -/
instance instZero : Zero (QuadNovikov3 R) := ⟨⟨0, 0, 0⟩⟩

/-- Inhabited instance on `QuadNovikov3 R` given by `0`. -/
instance instInhabited : Inhabited (QuadNovikov3 R) := ⟨0⟩

/-- Componentwise addition on `QuadNovikov3 R`. -/
instance instAdd : Add (QuadNovikov3 R) :=
  ⟨fun a b ↦ ⟨a.x₁ + b.x₁, a.x₂ + b.x₂, a.x₃ + b.x₃⟩⟩

/-- Componentwise negation on `QuadNovikov3 R`. -/
instance instNeg : Neg (QuadNovikov3 R) := ⟨fun a ↦ ⟨-a.x₁, -a.x₂, -a.x₃⟩⟩

/-- Componentwise subtraction on `QuadNovikov3 R`. -/
instance instSub : Sub (QuadNovikov3 R) :=
  ⟨fun a b ↦ ⟨a.x₁ - b.x₁, a.x₂ - b.x₂, a.x₃ - b.x₃⟩⟩

/-- Componentwise scalar action on `QuadNovikov3 R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (QuadNovikov3 R) :=
  ⟨fun s a ↦ ⟨s • a.x₁, s • a.x₂, s • a.x₃⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : QuadNovikov3 R).x₁ = 0 := rfl

@[simp, grind =] theorem zero_x₂ : (0 : QuadNovikov3 R).x₂ = 0 := rfl

@[simp, grind =] theorem zero_x₃ : (0 : QuadNovikov3 R).x₃ = 0 := rfl

@[simp, grind =] theorem add_x₁ (a b : QuadNovikov3 R) : (a + b).x₁ = a.x₁ + b.x₁ := rfl

@[simp, grind =] theorem add_x₂ (a b : QuadNovikov3 R) : (a + b).x₂ = a.x₂ + b.x₂ := rfl

@[simp, grind =] theorem add_x₃ (a b : QuadNovikov3 R) : (a + b).x₃ = a.x₃ + b.x₃ := rfl

@[simp, grind =] theorem neg_x₁ (a : QuadNovikov3 R) : (-a).x₁ = -a.x₁ := rfl

@[simp, grind =] theorem neg_x₂ (a : QuadNovikov3 R) : (-a).x₂ = -a.x₂ := rfl

@[simp, grind =] theorem neg_x₃ (a : QuadNovikov3 R) : (-a).x₃ = -a.x₃ := rfl

@[simp, grind =] theorem sub_x₁ (a b : QuadNovikov3 R) : (a - b).x₁ = a.x₁ - b.x₁ := rfl

@[simp, grind =] theorem sub_x₂ (a b : QuadNovikov3 R) : (a - b).x₂ = a.x₂ - b.x₂ := rfl

@[simp, grind =] theorem sub_x₃ (a b : QuadNovikov3 R) : (a - b).x₃ = a.x₃ - b.x₃ := rfl

@[simp, grind =] theorem smul_x₁ {R S : Type*} [SMul S R] (s : S) (a : QuadNovikov3 R) :
    (s • a).x₁ = s • a.x₁ := rfl

@[simp, grind =] theorem smul_x₂ {R S : Type*} [SMul S R] (s : S) (a : QuadNovikov3 R) :
    (s • a).x₂ = s • a.x₂ := rfl

@[simp, grind =] theorem smul_x₃ {R S : Type*} [SMul S R] (s : S) (a : QuadNovikov3 R) :
    (s • a).x₃ = s • a.x₃ := rfl

/-- Componentwise additive commutative group structure on `QuadNovikov3 R`. -/
instance instAddCommGroup : AddCommGroup (QuadNovikov3 R) :=
  Function.Injective.addCommGroup
    (fun a : QuadNovikov3 R ↦ (a.x₁, a.x₂, a.x₃))
    (fun _ _ h ↦ QuadNovikov3.ext (congrArg Prod.fst h)
      (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `QuadNovikov3 R`. -/
instance instModule : Module R (QuadNovikov3 R) :=
  Function.Injective.module R
    ⟨⟨fun a : QuadNovikov3 R ↦ (a.x₁, a.x₂, a.x₃), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ QuadNovikov3.ext (congrArg Prod.fst h)
      (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

/-- `QuadNovikov3 R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (QuadNovikov3 R) :=
  ⟨⟨⟨1, 0, 0⟩, 0, fun h ↦ one_ne_zero (congrArg x₁ h)⟩⟩

/-- First standard basis vector `e₁ = (1, 0, 0)` of `QuadNovikov3 R`. -/
def e₁ : QuadNovikov3 R := ⟨1, 0, 0⟩

/-- Second standard basis vector `e₂ = (0, 1, 0)` of `QuadNovikov3 R`. -/
def e₂ : QuadNovikov3 R := ⟨0, 1, 0⟩

/-- Third standard basis vector `e₃ = (0, 0, 1)` of `QuadNovikov3 R`. -/
def e₃ : QuadNovikov3 R := ⟨0, 0, 1⟩

@[simp] theorem e₁_x₁ : (e₁ : QuadNovikov3 R).x₁ = 1 := rfl

@[simp] theorem e₁_x₂ : (e₁ : QuadNovikov3 R).x₂ = 0 := rfl

@[simp] theorem e₁_x₃ : (e₁ : QuadNovikov3 R).x₃ = 0 := rfl

@[simp] theorem e₂_x₁ : (e₂ : QuadNovikov3 R).x₁ = 0 := rfl

@[simp] theorem e₂_x₂ : (e₂ : QuadNovikov3 R).x₂ = 1 := rfl

@[simp] theorem e₂_x₃ : (e₂ : QuadNovikov3 R).x₃ = 0 := rfl

@[simp] theorem e₃_x₁ : (e₃ : QuadNovikov3 R).x₁ = 0 := rfl

@[simp] theorem e₃_x₂ : (e₃ : QuadNovikov3 R).x₂ = 0 := rfl

@[simp] theorem e₃_x₃ : (e₃ : QuadNovikov3 R).x₃ = 1 := rfl

/-- Canonical `R`-linear coordinate equivalence `QuadNovikov3 R ≃ₗ[R] (Fin 3 → R)`. -/
def equivFin3 : QuadNovikov3 R ≃ₗ[R] (Fin 3 → R) where
  toFun a := ![a.x₁, a.x₂, a.x₃]
  invFun c := ⟨c 0, c 1, c 2⟩
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl
  left_inv a := QuadNovikov3.ext rfl rfl rfl
  right_inv c := by ext i; fin_cases i <;> rfl

@[simp]
theorem equivFin3_apply (a : QuadNovikov3 R) :
    equivFin3 a = ![a.x₁, a.x₂, a.x₃] := rfl

@[simp]
theorem equivFin3_symm_apply (c : Fin 3 → R) :
    (equivFin3 : QuadNovikov3 R ≃ₗ[R] (Fin 3 → R)).symm c = ⟨c 0, c 1, c 2⟩ := rfl

/-- Explicit `Fin 3`-indexed `R`-basis `(e₁, e₂, e₃)` of `QuadNovikov3 R`. -/
noncomputable def basis : Module.Basis (Fin 3) R (QuadNovikov3 R) :=
  Module.Basis.ofEquivFun equivFin3

@[simp]
theorem basis_repr_apply (a : QuadNovikov3 R) : ⇑(basis.repr a) = ![a.x₁, a.x₂, a.x₃] :=
  rfl

@[simp] theorem basis_zero : (basis : Module.Basis (Fin 3) R (QuadNovikov3 R)) 0 = e₁ := by
  ext <;> simp [basis]

@[simp] theorem basis_one : (basis : Module.Basis (Fin 3) R (QuadNovikov3 R)) 1 = e₂ := by
  ext <;> simp [basis]

@[simp] theorem basis_two : (basis : Module.Basis (Fin 3) R (QuadNovikov3 R)) 2 = e₃ := by
  ext <;> simp [basis]

/-- Coefficient vector of `QuadNovikov3.basis` as `![e₁, e₂, e₃]`. -/
theorem coe_basis : ⇑(basis : Module.Basis (Fin 3) R (QuadNovikov3 R)) = ![e₁, e₂, e₃] := by
  ext i <;> fin_cases i <;> simp

/-- `QuadNovikov3 R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (QuadNovikov3 R) :=
  Module.Free.of_basis (basis (R := R))

/-- `QuadNovikov3 R` is a finite `R`-module. -/
instance instModuleFinite : Module.Finite R (QuadNovikov3 R) :=
  Module.Finite.of_basis (basis (R := R))

/-- Over any commutative ring `R` satisfying the strong rank condition,
`Module.finrank R (QuadNovikov3 R) = 3`. -/
theorem finrank_eq_three [StrongRankCondition R] : Module.finrank R (QuadNovikov3 R) = 3 := by
  rw [Module.finrank_eq_card_basis (basis (R := R)), Fintype.card_fin]

/-- `Module.finrank ℚ (QuadNovikov3 ℚ) = 3`. -/
theorem finrank_rat_eq_three : Module.finrank ℚ (QuadNovikov3 ℚ) = 3 :=
  finrank_eq_three
end Linear

section Ring
variable {R : Type*} [CommRing R]

/-- Multiplication on `QuadNovikov3 R`:
`a * b = (0, a.x₁ * b.x₁, -2 * a.x₁ * b.x₂ + a.x₂ * b.x₁)`. -/
instance instMul : Mul (QuadNovikov3 R) where
  mul a b := ⟨0, a.x₁ * b.x₁, -2 * a.x₁ * b.x₂ + a.x₂ * b.x₁⟩

@[simp, grind =] theorem mul_x₁ (a b : QuadNovikov3 R) : (a * b).x₁ = 0 := rfl

@[simp, grind =] theorem mul_x₂ (a b : QuadNovikov3 R) : (a * b).x₂ = a.x₁ * b.x₁ := rfl

@[simp, grind =] theorem mul_x₃ (a b : QuadNovikov3 R) :
    (a * b).x₃ = -2 * a.x₁ * b.x₂ + a.x₂ * b.x₁ := rfl

/-- Distributive non-unital nonassociative ring structure on `QuadNovikov3 R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (QuadNovikov3 R) where
  left_distrib a b c := QuadNovikov3.ext (by simp) (by simp [mul_add]) (by simp; ring)
  right_distrib a b c := QuadNovikov3.ext (by simp) (by simp [add_mul]) (by simp; ring)
  zero_mul a := QuadNovikov3.ext (by simp) (by simp) (by simp)
  mul_zero a := QuadNovikov3.ext (by simp) (by simp) (by simp)

/-- Left scalar-tower compatibility `(r • a) * b = r • (a * b)` on `QuadNovikov3 R`. -/
instance instIsScalarTower : IsScalarTower R (QuadNovikov3 R) (QuadNovikov3 R) where
  smul_assoc r a b := QuadNovikov3.ext (by simp) (by simp [mul_assoc]) (by simp; ring)

/-- Right scalar compatibility `r • (a * b) = a * (r • b)` on `QuadNovikov3 R`. -/
instance instSMulCommClass : SMulCommClass R (QuadNovikov3 R) (QuadNovikov3 R) where
  smul_comm r a b := QuadNovikov3.ext (by simp) (by simp; ring) (by simp; ring)

/-- Left Novikov ring structure on `QuadNovikov3 R` over any commutative ring `R`. -/
instance instLeftNovikovRing : LeftNovikovRing (QuadNovikov3 R) where
  assoc_symm' a b c := QuadNovikov3.ext rfl (by simp [associator_apply]) <| by
    simp only [associator_apply, sub_x₃, mul_x₁, mul_x₂, mul_x₃]
    ring
  mul_right_comm' a b c := QuadNovikov3.ext rfl (by simp) <| by
    simp only [mul_x₁, mul_x₂, mul_x₃]
    ring

/-- Left Novikov `R`-algebra structure on `QuadNovikov3 R` over any commutative ring `R`. -/
instance instLeftNovikovAlgebra : LeftNovikovAlgebra R (QuadNovikov3 R) where
  smul_assoc := smul_mul_assoc
  smul_comm r x y := (mul_smul_comm r x y).symm

@[simp] theorem e₁_mul_e₁ : (e₁ : QuadNovikov3 R) * e₁ = e₂ := by ext <;> simp

@[simp] theorem e₁_mul_e₂ : (e₁ : QuadNovikov3 R) * e₂ = (-2 : R) • e₃ := by ext <;> simp

@[simp] theorem e₂_mul_e₁ : (e₂ : QuadNovikov3 R) * e₁ = e₃ := by ext <;> simp

@[simp] theorem e₂_mul_e₂ : (e₂ : QuadNovikov3 R) * e₂ = 0 := by ext <;> simp

@[simp] theorem e₃_mul (a : QuadNovikov3 R) : (e₃ : QuadNovikov3 R) * a = 0 := by ext <;> simp

@[simp] theorem mul_e₃ (a : QuadNovikov3 R) : a * (e₃ : QuadNovikov3 R) = 0 := by ext <;> simp

/-- Explicit associator on `(e₁, e₁, e₁)`: `associator e₁ e₁ e₁ = (3 : R) • e₃`. -/
theorem associator_e₁_e₁_e₁ :
    associator (e₁ : QuadNovikov3 R) e₁ e₁ = (3 : R) • e₃ := by
  ext <;> simp [associator_apply]; norm_num

/-- Non-commutativity of `QuadNovikov3 R` whenever `(3 : R) ≠ 0`. -/
theorem e₁_mul_e₂_ne_e₂_mul_e₁_of_three_ne_zero (h3 : (3 : R) ≠ 0) :
    (e₁ : QuadNovikov3 R) * e₂ ≠ e₂ * e₁ := by
  intro h
  have hx := congrArg x₃ h
  simp only [e₁_mul_e₂, smul_x₃, e₃_x₃, smul_eq_mul, mul_one, e₂_mul_e₁] at hx
  have h30 : (3 : R) = 0 := by
    calc (3 : R) = 1 - (-2) := by ring
      _ = 1 - 1 := by rw [← hx]
      _ = 0 := sub_self 1
  exact h3 h30

/-- Non-commutativity of `QuadNovikov3 ℚ` (`e₁ * e₂ ≠ e₂ * e₁`). -/
theorem e₁_mul_e₂_ne_e₂_mul_e₁ : (e₁ : QuadNovikov3 ℚ) * e₂ ≠ e₂ * e₁ :=
  e₁_mul_e₂_ne_e₂_mul_e₁_of_three_ne_zero (by norm_num)

/-- Existential non-commutativity witness for `QuadNovikov3 ℚ`. -/
theorem exists_mul_ne_comm : ∃ x y : QuadNovikov3 ℚ, x * y ≠ y * x :=
  ⟨e₁, e₂, e₁_mul_e₂_ne_e₂_mul_e₁⟩

/-- Non-associativity of `QuadNovikov3 R` at `(e₁, e₁, e₁)` whenever `(3 : R) ≠ 0`. -/
theorem mul_assoc_ne_e₁_of_three_ne_zero (h3 : (3 : R) ≠ 0) :
    ((e₁ : QuadNovikov3 R) * e₁) * e₁ ≠ e₁ * (e₁ * e₁) := by
  intro h
  have hassoc : associator (e₁ : QuadNovikov3 R) e₁ e₁ = 0 := sub_eq_zero.mpr h
  rw [associator_e₁_e₁_e₁] at hassoc
  have hx := congrArg x₃ hassoc
  simp only [smul_x₃, e₃_x₃, smul_eq_mul, mul_one, zero_x₃] at hx
  exact h3 hx

/-- Non-associativity of `QuadNovikov3 ℚ` at `(e₁, e₁, e₁)`. -/
theorem mul_assoc_ne_e₁ : ((e₁ : QuadNovikov3 ℚ) * e₁) * e₁ ≠ e₁ * (e₁ * e₁) :=
  mul_assoc_ne_e₁_of_three_ne_zero (by norm_num)

/-- Existential non-associativity witness for `QuadNovikov3 ℚ`. -/
theorem exists_mul_assoc_ne : ∃ x y z : QuadNovikov3 ℚ, (x * y) * z ≠ x * (y * z) :=
  ⟨e₁, e₁, e₁, mul_assoc_ne_e₁⟩
end Ring

section BilinearForm
variable {R : Type*} [CommRing R]

/-- Canonical symmetric invariant bilinear form on `QuadNovikov3 R`:
`quadForm3 a b = a.x₁ * b.x₃ + a.x₂ * b.x₂ + a.x₃ * b.x₁`. -/
def quadForm3 : LinearMap.BilinForm R (QuadNovikov3 R) :=
  LinearMap.mk₂ R (fun a b : QuadNovikov3 R ↦ a.x₁ * b.x₃ + a.x₂ * b.x₂ + a.x₃ * b.x₁)
    (fun a₁ a₂ b ↦ by simp only [add_x₁, add_x₂, add_x₃]; ring)
    (fun r a b ↦ by simp only [smul_x₁, smul_x₂, smul_x₃, smul_eq_mul]; ring)
    (fun a b₁ b₂ ↦ by simp only [add_x₁, add_x₂, add_x₃]; ring)
    (fun r a b ↦ by simp only [smul_x₁, smul_x₂, smul_x₃, smul_eq_mul]; ring)

/-- Pointwise evaluation of `QuadNovikov3.quadForm3`. -/
@[simp, grind =]
theorem quadForm3_apply (a b : QuadNovikov3 R) :
    quadForm3 a b = a.x₁ * b.x₃ + a.x₂ * b.x₂ + a.x₃ * b.x₁ := rfl

/-- Symmetry of `QuadNovikov3.quadForm3`. -/
theorem quadForm3_isSymm : (quadForm3 (R := R)).IsSymm :=
  ⟨fun a b ↦ by simp only [quadForm3_apply]; ring⟩

/-- Hong–Bai–Guo invariance of `QuadNovikov3.quadForm3` on `QuadNovikov3 R`. -/
theorem quadForm3_isInvariant : IsInvariantBilinForm (quadForm3 (R := R)) := by
  intro a b c
  simp only [quadForm3_apply, LeftNovikovRing.symmMul_def, add_x₁, add_x₂, add_x₃,
    mul_x₁, mul_x₂, mul_x₃]
  ring

/-- Nondegeneracy of `QuadNovikov3.quadForm3` over any commutative ring `R`. -/
theorem quadForm3_nondegenerate : (quadForm3 (R := R)).Nondegenerate := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h1 := ha e₃
    have h2 := ha e₂
    have h3 := ha e₁
    simp only [quadForm3_apply, e₃_x₁, e₃_x₂, e₃_x₃, e₂_x₁, e₂_x₂, e₂_x₃, e₁_x₁, e₁_x₂, e₁_x₃,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
    exact QuadNovikov3.ext h1 h2 h3
  · have h1 := hb e₃
    have h2 := hb e₂
    have h3 := hb e₁
    simp only [quadForm3_apply, e₃_x₁, e₃_x₂, e₃_x₃, e₂_x₁, e₂_x₂, e₂_x₃, e₁_x₁, e₁_x₂, e₁_x₃,
      one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3
    exact QuadNovikov3.ext h1 h2 h3

/-- Explicit `R`-linear Riesz isomorphism `QuadNovikov3 R ≃ₗ[R] Module.Dual R (QuadNovikov3 R)`
induced by `quadForm3`. -/
def quadForm3Equiv : QuadNovikov3 R ≃ₗ[R] Module.Dual R (QuadNovikov3 R) where
  toLinearMap := quadForm3 (R := R)
  invFun f := ⟨f e₃, f e₂, f e₁⟩
  left_inv a := by
    have h1 : quadForm3 (R := R) a e₃ = a.x₁ := by simp
    have h2 : quadForm3 (R := R) a e₂ = a.x₂ := by simp
    have h3 : quadForm3 (R := R) a e₁ = a.x₃ := by simp
    exact QuadNovikov3.ext h1 h2 h3
  right_inv f := by
    ext b
    have hdecomp : b = b.x₁ • e₁ + b.x₂ • e₂ + b.x₃ • e₃ := by
      ext <;> simp
    conv_rhs => rw [hdecomp]
    simp only [map_add, map_smul, smul_eq_mul]
    change f e₃ * b.x₃ + f e₂ * b.x₂ + f e₁ * b.x₁ =
      b.x₁ * f e₁ + b.x₂ * f e₂ + b.x₃ * f e₃
    ring

@[simp]
theorem quadForm3Equiv_apply (a b : QuadNovikov3 R) :
    quadForm3Equiv a b = quadForm3 a b := rfl

@[simp]
theorem quadForm3Equiv_symm_apply (f : Module.Dual R (QuadNovikov3 R)) :
    (quadForm3Equiv : QuadNovikov3 R ≃ₗ[R] Module.Dual R (QuadNovikov3 R)).symm f =
      ⟨f e₃, f e₂, f e₁⟩ := rfl

/-- Bijectivity of `quadForm3 : QuadNovikov3 R →ₗ[R] Module.Dual R (QuadNovikov3 R)` over any
commutative ring `R`. -/
theorem quadForm3_bijective : Function.Bijective (quadForm3 (R := R)) :=
  (quadForm3Equiv (R := R)).bijective

/-- Over any commutative ring `R`, `quadForm3` is a unimodular quadratic bilinear form on
`QuadNovikov3 R`. -/
theorem isUnimodularQuadraticBilinForm_quadForm3 :
    IsUnimodularQuadraticBilinForm (quadForm3 (R := R)) :=
  ⟨quadForm3_bijective, quadForm3_isSymm, quadForm3_isInvariant⟩

/-- Over any commutative ring `R`, `quadForm3` is a quadratic bilinear form on
`QuadNovikov3 R`. -/
theorem isQuadraticBilinForm_quadForm3_ring :
    IsQuadraticBilinForm (quadForm3 (R := R)) :=
  ⟨quadForm3_nondegenerate, quadForm3_isSymm, quadForm3_isInvariant⟩

/-- Over `ℚ`, `quadForm3` is a quadratic bilinear form on `QuadNovikov3 ℚ`, realizing
`(QuadNovikov3 ℚ, *, quadForm3)` as a $3$-dimensional non-associative, non-commutative quadratic
Novikov algebra. -/
theorem isQuadraticBilinForm_quadForm3 : IsQuadraticBilinForm (quadForm3 (R := ℚ)) :=
  isQuadraticBilinForm_quadForm3_ring
end BilinearForm

end QuadNovikov3

end LeftNovikovAlgebra
