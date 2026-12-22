module

public import PaperLib.Algebra.NonAssociative.LeftAlia.Coalgebra
public import PaperLib.Algebra.NonAssociative.LeftAlia.Representation
public import PaperLib.Algebra.NonAssociative.Novikov.Quadratic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Quadratic Left-Alia Algebras, Manin Triples, and Left-Alia Bialgebras

This module develops quadratic left-Alia algebras, invariant bilinear forms and invariant tensors,
Manin triples of left-Alia algebras, double constructions of commutative Frobenius algebras, and the
equivalence among Manin triples, canonical coadjoint matched pairs, and left-Alia bialgebras over an
arbitrary commutative ring `R`.

## Main declarations

- `PaperLib.LeftAlia.IsInvariantBilin`, `PaperLib.LeftAlia.IsInvariantBilin.skew_second`,
  `PaperLib.LeftAlia.IsQuadraticLeftAlia`,
  `PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv`,
  `PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv_eq_novikov_toDualEquiv`,
  `PaperLib.LeftAlia.isInvariantBilin_and_novikov_iff_isTrivial`,
  `PaperLib.LeftAlia.not_isQuadraticLeftAlia_quadNovikov3_quadForm3`,
  `PaperLib.LeftAlia.IsQuadraticLeftAlia.isRepEquiv_adjoint_coadjoint`,
  `PaperLib.LeftAlia.isInvariantBilin_specialBracket_adjoint`,
  `PaperLib.LeftAlia.isQuadraticLeftAlia_specialBracket_adjoint`,
  `PaperLib.LeftAlia.assocSpecialBracket`.
- `PaperLib.LeftAlia.doublePairing`, `PaperLib.LeftAlia.isSymm_doublePairing`,
  `PaperLib.LeftAlia.bijective_doublePairing`,
  `PaperLib.LeftAlia.isInvariantBilin_semidirect_coadjoint`,
  `PaperLib.LeftAlia.IsLeftAlia.isQuadraticLeftAlia_semidirect_coadjoint`,
  `PaperLib.LeftAlia.isQuadraticLeftAlia_lie_semidirect_coadjoint`.
- `PaperLib.LeftAlia.tensorInvAction`, `PaperLib.LeftAlia.IsInvariantTensor`,
  `PaperLib.LeftAlia.bilinTensor`, `PaperLib.LeftAlia.pairTensor2_bilinTensor`,
  `PaperLib.LeftAlia.tensorSwap_bilinTensor_eq_self_iff`,
  `PaperLib.LeftAlia.isInvariantTensor_bilinTensor_iff`,
  `PaperLib.LeftAlia.isQuadraticLeftAlia_iff_tensorSwap_and_isInvariantTensor`.
- `PaperLib.LeftAlia.IsManinTriple`, `PaperLib.LeftAlia.isManinTriple_iff_isQuadraticLeftAlia`,
  `PaperLib.LeftAlia.isManinTriple_doubleCommFrobenius`,
  `PaperLib.LeftAlia.isManinTriple_doubleCommFrobenius_of_isReflexive`,
  `PaperLib.LeftAlia.coadjointDoubleBracket`,
  `PaperLib.LeftAlia.eq_coadjointDoubleBracket_of_isManinTriple`,
  `PaperLib.LeftAlia.exists_isManinTriple_iff_isMatchedPair`.
- `PaperLib.LeftAlia.isMatchedPair_coadjoint_iff_isLeftAliaBialgebra`,
  `PaperLib.LeftAlia.maninTriple_matchedPair_bialgebra_tfae`,
  `PaperLib.LeftAlia.maninTriple_matchedPair_bialgebra_tfae_of_dualBracket`.
- `PaperLib.LeftAlia.isMatchedPair_coadjoint_witnessRat`,
  `PaperLib.LeftAlia.isManinTriple_coadjoint_witnessRat`,
  `PaperLib.LeftAlia.exists_isManinTriple_witnessRat`,
  `PaperLib.LeftAlia.not_exists_isManinTriple_incompatRat`, `PaperLib.LeftAlia.dotBilinRat`,
  `PaperLib.LeftAlia.not_isInvariantBilin_witnessBracketRat_dotBilinRat`.

## References

* Kang Chuangchuang, Liu Guilai, Wang Zhuo, Yu Shizhuo, *Manin triples and bialgebras of
  Left-Alia algebras associated to invariant theory*, arXiv:2403.05339 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.LeftAlia

/-! ### 1. Quadratic left-Alia algebras and invariant bilinear forms -/

section Quadratic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear form `B` on `(A, μ)` is *invariant* if
`B (μ x y) z = B x (μ z y - μ y z)` for all `x, y, z : A`. -/
@[expose] def IsInvariantBilin (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B (μ x y) z = B x (μ z y - μ y z)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsInvariantBilin`. -/
theorem isInvariantBilin_def (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsInvariantBilin μ B ↔ ∀ x y z : A, B (μ x y) z = B x (μ z y - μ y z) := Iff.rfl

@[grind =] theorem isInvariantBilin_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    IsInvariantBilin μ B ↔ ∀ x y z : A, B (μ x y) z = B x (μ z y - μ y z) := Iff.rfl

/-- Any bilinear form is invariant for the zero bracket. -/
theorem isInvariantBilin_zero_bracket (B : LinearMap.BilinForm R A) :
    IsInvariantBilin (0 : A →ₗ[R] A →ₗ[R] A) B := fun _ _ _ ↦ by simp

/-- A symmetric invariant bilinear form on `(A, μ)` satisfies `B (μ x y) z + B y (μ x z) = 0`. -/
theorem IsInvariantBilin.skew_second {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hInv : IsInvariantBilin μ B) (hSymm : B.IsSymm) (x y z : A) :
    B (μ x y) z + B y (μ x z) = 0 := by
  rw [hInv x y z, hSymm.eq y (μ x z), hInv x z y, ← map_add]
  have hzero : (μ z y - μ y z) + (μ y z - μ z y) = 0 := by abel
  rw [hzero, map_zero]

/-- A *quadratic left-Alia algebra* over `R` is a left-Alia algebra `(A, μ)` equipped with a
symmetric, bijective (nondegenerate), invariant `R`-bilinear form `B`. -/
@[expose] def IsQuadraticLeftAlia (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  IsLeftAlia μ ∧ B.IsSymm ∧ Function.Bijective B ∧ IsInvariantBilin μ B

/-- Definitional unfolding of `PaperLib.LeftAlia.IsQuadraticLeftAlia`. -/
theorem isQuadraticLeftAlia_def (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsQuadraticLeftAlia μ B ↔
      IsLeftAlia μ ∧ B.IsSymm ∧ Function.Bijective B ∧ IsInvariantBilin μ B := Iff.rfl

@[grind =] theorem isQuadraticLeftAlia_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    IsQuadraticLeftAlia μ B ↔
      IsLeftAlia μ ∧ B.IsSymm ∧ Function.Bijective B ∧ IsInvariantBilin μ B := Iff.rfl

/-- Extract `IsLeftAlia μ` from `IsQuadraticLeftAlia μ B`. -/
theorem IsQuadraticLeftAlia.isLeftAlia {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticLeftAlia μ B) : IsLeftAlia μ := h.1

/-- Extract `B.IsSymm` from `IsQuadraticLeftAlia μ B`. -/
theorem IsQuadraticLeftAlia.isSymm {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticLeftAlia μ B) : B.IsSymm := h.2.1

/-- Extract `Function.Bijective B` from `IsQuadraticLeftAlia μ B`. -/
theorem IsQuadraticLeftAlia.bijective {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticLeftAlia μ B) : Function.Bijective B := h.2.2.1

/-- Extract `IsInvariantBilin μ B` from `IsQuadraticLeftAlia μ B`. -/
theorem IsQuadraticLeftAlia.isInvariantBilin {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticLeftAlia μ B) : IsInvariantBilin μ B := h.2.2.2

/-- The `R`-linear Riesz isomorphism `A ≃ₗ[R] Module.Dual R A` induced by a quadratic left-Alia
algebra `(A, μ, B)`. -/
@[expose] noncomputable def IsQuadraticLeftAlia.toLeftAliaDualEquiv {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) : A ≃ₗ[R] Module.Dual R A :=
  LinearEquiv.ofBijective B h.2.2.1

/-- Definitional unfolding of `PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv`. -/
theorem IsQuadraticLeftAlia.toLeftAliaDualEquiv_def {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) :
    h.toLeftAliaDualEquiv = LinearEquiv.ofBijective B h.2.2.1 := rfl

/-- Pointwise evaluation of `PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv`. -/
@[simp, grind =] theorem IsQuadraticLeftAlia.toLeftAliaDualEquiv_apply {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) (x y : A) :
    h.toLeftAliaDualEquiv x y = B x y := rfl

/-- Inverse pairing identity `B (h.toLeftAliaDualEquiv.symm a) y = a y`. -/
@[simp, grind =] theorem IsQuadraticLeftAlia.apply_toLeftAliaDualEquiv_symm {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) (a : Module.Dual R A) (y : A) :
    B (h.toLeftAliaDualEquiv.symm a) y = a y := by
  rw [← h.toLeftAliaDualEquiv_apply, LinearEquiv.apply_symm_apply]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv`.
Although both maps realize the underlying Riesz isomorphism `A ≃ₗ[R] Module.Dual R A` of a
bijective bilinear form `B`, `PaperLib.LeftAlia.IsQuadraticLeftAlia` (unbundled bilinear bracket
with left-Alia invariance `B (μ x y) z = B x (μ z y - μ y z)`) is mathematically distinct from
`LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm` (bundled `NonUnitalNonAssocRing` with
Hong–Bai–Guo invariance `B (x * y) z = -B y (x * z + z * x)`). -/
noncomputable abbrev IsQuadraticLeftAlia.toDualEquiv {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) : A ≃ₗ[R] Module.Dual R A :=
  h.toLeftAliaDualEquiv

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`PaperLib.LeftAlia.IsQuadraticLeftAlia.toLeftAliaDualEquiv_apply`. -/
theorem IsQuadraticLeftAlia.toDualEquiv_apply {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) (x y : A) :
    h.toDualEquiv x y = B x y := rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`PaperLib.LeftAlia.IsQuadraticLeftAlia.apply_toLeftAliaDualEquiv_symm`. -/
theorem IsQuadraticLeftAlia.apply_toDualEquiv_symm {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) (a : Module.Dual R A) (y : A) :
    B (h.toDualEquiv.symm a) y = a y :=
  h.apply_toLeftAliaDualEquiv_symm a y

/-- For a quadratic left-Alia algebra `(A, μ, B)`, `h.toLeftAliaDualEquiv` is an equivalence
between the adjoint representation `(leftMul μ, rightMul μ)` and the coadjoint representation. -/
theorem IsQuadraticLeftAlia.isRepEquiv_adjoint_coadjoint {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticLeftAlia μ B) :
    IsRepEquiv (leftMul μ) (rightMul μ) (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ)) h.toLeftAliaDualEquiv := by
  rw [isRepEquiv_iff]
  refine ⟨fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩
  · simp only [IsQuadraticLeftAlia.toLeftAliaDualEquiv_apply, leftMul_apply, negDualMap_apply]
    exact eq_neg_of_add_eq_zero_left (h.isInvariantBilin.skew_second h.isSymm x y z)
  · simp only [IsQuadraticLeftAlia.toLeftAliaDualEquiv_apply, rightMul_apply, LinearMap.sub_apply,
      negDualMap_apply, leftMul_apply]
    rw [h.isInvariantBilin y x z, map_sub]; abel

end Quadratic

section NovikovComparison

/-- Whenever a non-unital non-associative `R`-algebra carries both a quadratic left-Alia structure
`hL : IsQuadraticLeftAlia μ B` and a unimodular quadratic Novikov bilinear form
`hN : LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm B` with the same bilinear form `B`, their
Riesz dual isomorphisms `A ≃ₗ[R] Module.Dual R A` coincide. -/
theorem IsQuadraticLeftAlia.toLeftAliaDualEquiv_eq_novikov_toDualEquiv
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hL : IsQuadraticLeftAlia μ B)
    (hN : LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm B) :
    hL.toLeftAliaDualEquiv = hN.toDualEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Exact distinction between left-Alia invariance and Hong–Bai–Guo Novikov invariance: for a
symmetric nondegenerate bilinear form `B` on a non-unital non-associative `R`-algebra whose
multiplication is realized by `μ : A →ₗ[R] A →ₗ[R] A`, `B` is simultaneously left-Alia invariant
and Novikov invariant if and only if the multiplication on `A` is identically zero. -/
theorem isInvariantBilin_and_novikov_iff_isTrivial
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hμ : ∀ x y : A, μ x y = x * y)
    {B : LinearMap.BilinForm R A} (hSymm : B.IsSymm) (hNond : B.Nondegenerate) :
    (IsInvariantBilin μ B ∧ LeftNovikovAlgebra.IsInvariantBilinForm B) ↔
      LeftNovikovRing.IsTrivial A := by
  constructor
  · rintro ⟨hLA, hNov⟩ y z
    refine hNond.2 (y * z) fun x ↦ ?_
    have h1 : B (x * y) z = B x (z * y) := hNov.apply_mul_eq_apply_mul_right hSymm x y z
    have h2 : B (x * y) z = B x (z * y) - B x (y * z) := by
      simpa only [hμ, map_sub] using hLA x y z
    exact sub_eq_self.mp (h2.symm.trans h1)
  · intro hTriv
    rw [LeftNovikovRing.isTrivial_iff] at hTriv
    refine ⟨fun x y z ↦ ?_, fun a b c ↦ ?_⟩
    · simp [hμ, hTriv]
    · simp [LeftNovikovRing.symmMul_def, hTriv]

/-- Concrete separation over any nontrivial commutative ring `R`: on `QuadNovikov3 R`,
`quadForm3` is a unimodular quadratic Novikov bilinear form, yet fails to be a quadratic left-Alia
form for `LeftNovikovAlgebra.mulLeft R`. -/
theorem not_isQuadraticLeftAlia_quadNovikov3_quadForm3 (R : Type*) [CommRing R] [Nontrivial R] :
    LeftNovikovAlgebra.IsUnimodularQuadraticBilinForm
        (LeftNovikovAlgebra.QuadNovikov3.quadForm3 (R := R)) ∧
      ¬ IsQuadraticLeftAlia
          (LeftNovikovAlgebra.mulLeft R (A := LeftNovikovAlgebra.QuadNovikov3 R))
          (LeftNovikovAlgebra.QuadNovikov3.quadForm3 (R := R)) := by
  refine ⟨LeftNovikovAlgebra.QuadNovikov3.isUnimodularQuadraticBilinForm_quadForm3, fun hLA ↦ ?_⟩
  have hTriv : LeftNovikovRing.IsTrivial (LeftNovikovAlgebra.QuadNovikov3 R) :=
    (isInvariantBilin_and_novikov_iff_isTrivial (fun _ _ ↦ rfl)
      LeftNovikovAlgebra.QuadNovikov3.quadForm3_isSymm
      LeftNovikovAlgebra.QuadNovikov3.quadForm3_nondegenerate).mp
      ⟨hLA.isInvariantBilin, LeftNovikovAlgebra.QuadNovikov3.quadForm3_isInvariant⟩
  have h0 : (LeftNovikovAlgebra.QuadNovikov3.e₁ : LeftNovikovAlgebra.QuadNovikov3 R) *
      LeftNovikovAlgebra.QuadNovikov3.e₁ = 0 := hTriv _ _
  rw [LeftNovikovAlgebra.QuadNovikov3.e₁_mul_e₁] at h0
  have hx := congrArg LeftNovikovAlgebra.QuadNovikov3.x₂ h0
  simp at hx

end NovikovComparison

section SpecialBrackets

variable {R : Type*} [CommRing R]

/-- On a commutative associative `R`-algebra `A` with an invariant bilinear form `B`, the special
bracket `specialBracket f (-fHat)` is `B`-invariant whenever `fHat` is `B`-adjoint to `f`. -/
theorem isInvariantBilin_specialBracket_adjoint {A : Type*} [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R A) (hAssocInv : ∀ x y z : A, B (x * y) z = B x (y * z))
    (f fHat : A →ₗ[R] A) (hAdj : ∀ x y : A, B (fHat x) y = B x (f y)) :
    IsInvariantBilin (specialBracket f (-fHat)) B := by
  intro x y z
  simp only [specialBracket_apply, LinearMap.neg_apply, ← sub_eq_add_neg, map_sub,
    LinearMap.sub_apply]
  rw [hAssocInv x (f y) z, hAdj (x * y) z, hAssocInv x y (f z), mul_comm (f y) z, mul_comm z y]
  abel

/-- When `B` is additionally symmetric and bijective on a commutative associative `R`-algebra `A`,
`(A, specialBracket f (-fHat), B)` is a quadratic left-Alia algebra. -/
theorem isQuadraticLeftAlia_specialBracket_adjoint {A : Type*} [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R A) (hSymm : B.IsSymm) (hBij : Function.Bijective B)
    (hAssocInv : ∀ x y z : A, B (x * y) z = B x (y * z)) (f fHat : A →ₗ[R] A)
    (hAdj : ∀ x y : A, B (fHat x) y = B x (f y)) :
    IsQuadraticLeftAlia (specialBracket f (-fHat)) B :=
  ⟨isLeftAlia_specialBracket f (-fHat), hSymm, hBij,
    isInvariantBilin_specialBracket_adjoint B hAssocInv f fHat hAdj⟩

/-- Special bracket `mul x (f y) + g (mul x y)` associated to an unbundled `R`-bilinear
multiplication `mul` (not necessarily unital) and `R`-linear maps `f, g`. -/
@[expose] def assocSpecialBracket {M : Type*} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (f g : M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y : M ↦ mul x (f y) + g (mul x y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])

/-- Definitional unfolding of `PaperLib.LeftAlia.assocSpecialBracket`. -/
theorem assocSpecialBracket_def {M : Type*} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (f g : M →ₗ[R] M) (x y : M) :
    assocSpecialBracket mul f g x y = mul x (f y) + g (mul x y) := rfl

@[simp, grind =] theorem assocSpecialBracket_apply {M : Type*} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (f g : M →ₗ[R] M) (x y : M) :
    assocSpecialBracket mul f g x y = mul x (f y) + g (mul x y) := rfl

/-- Any commutative associative `R`-bilinear multiplication `mul` yields a left-Alia algebra under
`assocSpecialBracket mul f g`. -/
theorem isLeftAlia_assocSpecialBracket {M : Type*} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (hComm : ∀ x y : M, mul x y = mul y x)
    (hAssoc : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)) (f g : M →ₗ[R] M) :
    IsLeftAlia (assocSpecialBracket mul f g) := by
  rw [isLeftAlia_iff_symJacobi_eq_zero]
  intro x y z
  have hsub : ∀ a b : M, assocSpecialBracket mul f g a b - assocSpecialBracket mul f g b a =
      mul a (f b) - mul b (f a) := fun a b ↦ by
    simp only [assocSpecialBracket_apply, hComm b a]; abel
  rw [symJacobi_apply, hsub x y, hsub y z, hsub z x]
  simp only [assocSpecialBracket_apply, map_sub, LinearMap.sub_apply]
  have hre : ∀ a b c : M, mul (mul a (f b)) (f c) = mul a (mul (f b) (f c)) ∧
      mul (mul a (f b)) c = mul (mul c a) (f b) := fun a b c ↦
    ⟨hAssoc a (f b) (f c), by rw [hAssoc, hComm (f b) c, ← hAssoc, hComm a c]⟩
  rw [(hre x y z).1, (hre y x z).1, (hre y z x).1, (hre z y x).1, (hre z x y).1, (hre x z y).1,
    (hre x y z).2, (hre y x z).2, (hre y z x).2, (hre z y x).2, (hre z x y).2, (hre x z y).2,
    hComm (f y) (f z), hComm (f x) (f z), hComm (f x) (f y), hComm z x, hComm x y, hComm y z]
  abel

/-- For any commutative `R`-bilinear multiplication `mul` with invariant bilinear form `B` and
`B`-adjoint maps `f, fHat`, `assocSpecialBracket mul f (-fHat)` is `B`-invariant. -/
theorem isInvariantBilin_assocSpecialBracket_adjoint {M : Type*} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (hComm : ∀ x y : M, mul x y = mul y x)
    (B : LinearMap.BilinForm R M) (hMulInv : ∀ x y z : M, B (mul x y) z = B x (mul y z))
    (f fHat : M →ₗ[R] M) (hAdj : ∀ x y : M, B (fHat x) y = B x (f y)) :
    IsInvariantBilin (assocSpecialBracket mul f (-fHat)) B := by
  intro x y z
  simp only [assocSpecialBracket_apply, LinearMap.neg_apply, ← sub_eq_add_neg, map_sub,
    LinearMap.sub_apply]
  rw [hMulInv x (f y) z, hAdj (mul x y) z, hMulInv x y (f z), hComm (f y) z, hComm z y]
  abel

end SpecialBrackets

/-! ### 2. Hyperbolic double pairing and coadjoint semi-direct products -/

section DoublePairing

/-- The natural hyperbolic symmetric `R`-bilinear pairing on `A × Module.Dual R A` defined by
`doublePairing R A (x, a) (y, b) = b x + a y`. -/
@[expose] def doublePairing (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    LinearMap.BilinForm R (A × Module.Dual R A) :=
  LinearMap.mk₂ R (fun u v : A × Module.Dual R A ↦ v.2 u.1 + u.2 v.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- `doublePairing R A` is symmetric. -/
theorem isSymm_doublePairing (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    (doublePairing R A).IsSymm := ⟨fun _ _ ↦ add_comm _ _⟩

/-- On any reflexive `R`-module `A`, `doublePairing R A` is bijective (nondegenerate). -/
theorem bijective_doublePairing (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [Module.IsReflexive R A] :
    Function.Bijective (doublePairing R A) := by
  let e : (A × Module.Dual R A) ≃ₗ[R] Module.Dual R (A × Module.Dual R A) :=
    (LinearEquiv.prodComm R A (Module.Dual R A)).trans
      (((LinearEquiv.refl R (Module.Dual R A)).prodCongr (Module.evalEquiv R A)).trans
        (Module.dualProdDualEquivDual R A (Module.Dual R A)))
  have he : e.toLinearMap = doublePairing R A := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    simp only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Module.dualProdDualEquivDual_apply,
      LinearMap.coprod_apply, Prod.fst_swap, Prod.snd_swap, Module.evalEquiv_apply,
      Module.Dual.eval_apply, doublePairing, LinearMap.mk₂_apply]
    exact add_comm _ _
  rw [← he]
  exact e.bijective

/-- Specialization of `bijective_doublePairing` to a finitely generated free `R`-module `A`. -/
theorem bijective_doublePairing_of_free (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [Module.Free R A] [Module.Finite R A] : Function.Bijective (doublePairing R A) :=
  bijective_doublePairing R A

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Definitional unfolding of `PaperLib.LeftAlia.doublePairing`. -/
theorem doublePairing_def (u v : A × Module.Dual R A) :
    doublePairing R A u v = v.2 u.1 + u.2 v.1 := rfl

@[simp, grind =] theorem doublePairing_apply (u v : A × Module.Dual R A) :
    doublePairing R A u v = v.2 u.1 + u.2 v.1 := rfl

/-- Explicit pair evaluation of `PaperLib.LeftAlia.doublePairing`. -/
theorem doublePairing_mk (x y : A) (a b : Module.Dual R A) :
    doublePairing R A (x, a) (y, b) = b x + a y := rfl

/-- `doublePairing R A` is invariant on the coadjoint semi-direct product bracket for any
`R`-bilinear map `μ` on any `R`-module `A`. -/
theorem isInvariantBilin_semidirect_coadjoint (μ : A →ₗ[R] A →ₗ[R] A) :
    IsInvariantBilin (semidirectBracket μ (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ))) (doublePairing R A) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
  simp only [semidirectBracket_apply, doublePairing_apply, Prod.mk_sub_mk, LinearMap.add_apply,
    LinearMap.sub_apply, negDualMap_apply, leftMul_apply, rightMul_apply, map_sub]
  abel

/-- For any left-Alia algebra `(A, μ)` on a reflexive `R`-module `A`, the coadjoint semi-direct
product `(A × Module.Dual R A, doublePairing R A)` is a quadratic left-Alia algebra. -/
theorem IsLeftAlia.isQuadraticLeftAlia_semidirect_coadjoint [Module.IsReflexive R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsQuadraticLeftAlia (semidirectBracket μ (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ))) (doublePairing R A) :=
  ⟨hμ.isRepresentation_coadjoint.isLeftAlia_semidirect hμ, isSymm_doublePairing R A,
    bijective_doublePairing R A, isInvariantBilin_semidirect_coadjoint μ⟩

/-- For any Lie `R`-algebra `L`, the coadjoint semi-direct product of `lieBracket R L` uses
`(negDualMap (LieAlgebra.ad R L), (2 : R) • negDualMap (LieAlgebra.ad R L))`. -/
theorem semidirectBracket_coadjoint_lieBracket (L : Type*) [LieRing L] [LieAlgebra R L] :
    semidirectBracket (lieBracket R L) (negDualMap (leftMul (lieBracket R L)))
        (negDualMap (leftMul (lieBracket R L)) - negDualMap (rightMul (lieBracket R L))) =
      semidirectBracket (lieBracket R L) (negDualMap (LieAlgebra.ad R L))
        ((2 : R) • negDualMap (LieAlgebra.ad R L)) := by
  rw [leftMul_lieBracket, rightMul_lieBracket, negDualMap_neg, sub_neg_eq_add, two_smul]

/-- For any Lie `R`-algebra `L` whose underlying `R`-module is reflexive, the coadjoint semi-direct
product `L ⋉_{ad*, 2 ad*} L*` equipped with `doublePairing R L` is a quadratic left-Alia algebra.
-/
theorem isQuadraticLeftAlia_lie_semidirect_coadjoint (L : Type*) [LieRing L] [LieAlgebra R L]
    [Module.IsReflexive R L] :
    IsQuadraticLeftAlia (semidirectBracket (lieBracket R L) (negDualMap (LieAlgebra.ad R L))
      ((2 : R) • negDualMap (LieAlgebra.ad R L))) (doublePairing R L) := by
  rw [← semidirectBracket_coadjoint_lieBracket (R := R) L]
  exact (isLeftAlia_lieBracket R L).isQuadraticLeftAlia_semidirect_coadjoint

end DoublePairing

/-! ### 3. Invariant tensors and tensor characterization of quadratic left-Alia algebras -/

section InvariantTensors

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The linear action `h : A →ₗ[R] Module.End R (A ⊗[R] A)` defined by
`h(x) = (rightMul μ x - leftMul μ x) ⊗ id - id ⊗ rightMul μ x`. -/
@[expose] def tensorInvAction (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R (A ⊗[R] A) where
  toFun x := (rightMul μ x - leftMul μ x).rTensor A - (rightMul μ x).lTensor A
  map_add' x y := TensorProduct.ext' fun u v ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, rightMul_apply, leftMul_apply, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add]
    abel
  map_smul' r x := TensorProduct.ext' fun u v ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, rightMul_apply, leftMul_apply, RingHom.id_apply,
      TensorProduct.sub_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub]

/-- Definitional unfolding of `PaperLib.LeftAlia.tensorInvAction`. -/
theorem tensorInvAction_def (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    tensorInvAction μ x = (rightMul μ x - leftMul μ x).rTensor A - (rightMul μ x).lTensor A :=
  rfl

@[simp, grind =] theorem tensorInvAction_apply_tmul (μ : A →ₗ[R] A →ₗ[R] A) (x u v : A) :
    tensorInvAction μ x (u ⊗ₜ[R] v) = (μ u x - μ x u) ⊗ₜ[R] v - u ⊗ₜ[R] μ v x := by
  simp [tensorInvAction_def, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.sub_tmul]

/-- A tensor `r : A ⊗[R] A` is *invariant* on `(A, μ)` if `tensorInvAction μ x r = 0` for all
`x : A`. -/
@[expose] def IsInvariantTensor (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : Prop :=
  ∀ x : A, tensorInvAction μ x r = 0

/-- Definitional unfolding of `PaperLib.LeftAlia.IsInvariantTensor`. -/
theorem isInvariantTensor_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    IsInvariantTensor μ r ↔ ∀ x : A, tensorInvAction μ x r = 0 := Iff.rfl

@[grind =] theorem isInvariantTensor_iff (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    IsInvariantTensor μ r ↔ ∀ x : A, tensorInvAction μ x r = 0 := Iff.rfl

/-- The zero tensor `0 : A ⊗[R] A` is invariant on every `(A, μ)`. -/
theorem isInvariantTensor_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    IsInvariantTensor μ (0 : A ⊗[R] A) := fun _ ↦ by simp

/-- The tensor `bilinTensor B hBij : A ⊗[R] A` associated to a bijective bilinear form `B` on a
finitely generated free `R`-module `A`, characterized by
`pairTensor2 a b (bilinTensor B hBij) = b ((LinearEquiv.ofBijective B hBij).symm a)`. -/
@[expose] noncomputable def bilinTensor [Module.Free R A] [Module.Finite R A]
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) : A ⊗[R] A :=
  (Module.evalEquiv R (A ⊗[R] A)).symm
    (TensorProduct.lift ((Module.Dual.eval R A).comp
      (LinearEquiv.ofBijective B hBij).symm.toLinearMap) ∘ₗ
      (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap)

/-- Definitional unfolding of `PaperLib.LeftAlia.bilinTensor`. -/
theorem bilinTensor_def [Module.Free R A] [Module.Finite R A]
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) :
    bilinTensor B hBij =
      (Module.evalEquiv R (A ⊗[R] A)).symm
        (TensorProduct.lift ((Module.Dual.eval R A).comp
          (LinearEquiv.ofBijective B hBij).symm.toLinearMap) ∘ₗ
          (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap) := rfl

@[simp, grind =] theorem pairTensor2_bilinTensor [Module.Free R A] [Module.Finite R A]
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) (a b : Module.Dual R A) :
    pairTensor2 a b (bilinTensor B hBij) = b ((LinearEquiv.ofBijective B hBij).symm a) := by
  rw [pairTensor2_def, bilinTensor_def, Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← TensorProduct.toLinearMap_dualDistribEquiv,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Dual.eval_apply]

/-- `bilinTensor B hBij` is symmetric (`tensorSwap R A r = r`) if and only if `B` is symmetric. -/
theorem tensorSwap_bilinTensor_eq_self_iff [Module.Free R A] [Module.Finite R A]
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) :
    tensorSwap R A (bilinTensor B hBij) = bilinTensor B hBij ↔ B.IsSymm := by
  let e : A ≃ₗ[R] Module.Dual R A := LinearEquiv.ofBijective B hBij
  rw [LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h x y ↦ ?_, fun h ↦ sub_eq_zero.mp (eq_zero_of_forall_pairTensor2_eq_zero ?_)⟩
  · have hp := congrArg (pairTensor2 (e x) (e y)) h
    rw [pairTensor2_tensorSwap, pairTensor2_bilinTensor, pairTensor2_bilinTensor] at hp
    change e x (e.symm (e y)) = e y (e.symm (e x)) at hp
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hp
  · intro a b
    rw [map_sub, pairTensor2_tensorSwap, pairTensor2_bilinTensor, pairTensor2_bilinTensor]
    have hxy := h (e.symm b) (e.symm a)
    change e (e.symm b) (e.symm a) = e (e.symm a) (e.symm b) at hxy
    rw [e.apply_symm_apply, e.apply_symm_apply] at hxy
    change a (e.symm b) - b (e.symm a) = 0
    exact sub_eq_zero.mpr hxy.symm

/-- Under symmetry of `B`, `bilinTensor B hBij` is invariant on `(A, μ)` if and only if `B` is
invariant on `(A, μ)`. -/
theorem isInvariantTensor_bilinTensor_iff [Module.Free R A] [Module.Finite R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B)
    (hSymm : B.IsSymm) :
    IsInvariantTensor μ (bilinTensor B hBij) ↔ IsInvariantBilin μ B := by
  let e : A ≃ₗ[R] Module.Dual R A := LinearEquiv.ofBijective B hBij
  have hpair : ∀ x y z : A,
      pairTensor2 (e x) (e z) (tensorInvAction μ y (bilinTensor B hBij)) =
        B x (μ z y - μ y z) - B (μ x y) z := fun x y z ↦ by
    rw [tensorInvAction_def, LinearMap.sub_apply, map_sub, pairTensor2_rTensor, pairTensor2_lTensor,
      pairTensor2_bilinTensor, pairTensor2_bilinTensor]
    have h1 : e z (e.symm ((rightMul μ y - leftMul μ y).dualMap (e x))) =
        B x (μ z y - μ y z) := by
      have hsym : e z (e.symm ((rightMul μ y - leftMul μ y).dualMap (e x))) =
          e (e.symm ((rightMul μ y - leftMul μ y).dualMap (e x))) z := hSymm.eq z _
      rw [hsym, e.apply_symm_apply, LinearMap.dualMap_apply, LinearMap.sub_apply,
        rightMul_apply, leftMul_apply]
      rfl
    have h2 : (rightMul μ y).dualMap (e z) (e.symm (e x)) = B (μ x y) z := by
      rw [e.symm_apply_apply, LinearMap.dualMap_apply, rightMul_apply]
      exact hSymm.eq z (μ x y)
    rw [h1, h2]
  rw [isInvariantTensor_iff, isInvariantBilin_iff]
  refine ⟨fun h x y z ↦ ?_, fun h y ↦ eq_zero_of_forall_pairTensor2_eq_zero fun a c ↦ ?_⟩
  · have hp := congrArg (pairTensor2 (e x) (e z)) (h y)
    rw [map_zero, hpair x y z] at hp
    exact (sub_eq_zero.mp hp).symm
  · rw [← e.apply_symm_apply a, ← e.apply_symm_apply c, hpair]
    exact sub_eq_zero.mpr (h (e.symm a) y (e.symm c)).symm

/-- Tensor characterization of quadratic left-Alia algebras on a finitely generated free
`R`-module `A`. -/
theorem isQuadraticLeftAlia_iff_tensorSwap_and_isInvariantTensor [Module.Free R A]
    [Module.Finite R A] {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) :
    IsQuadraticLeftAlia μ B ↔
      tensorSwap R A (bilinTensor B hBij) = bilinTensor B hBij ∧
        IsInvariantTensor μ (bilinTensor B hBij) := by
  rw [isQuadraticLeftAlia_iff, tensorSwap_bilinTensor_eq_self_iff]
  refine ⟨fun ⟨_, hSymm, _, hInv⟩ ↦
      ⟨hSymm, (isInvariantTensor_bilinTensor_iff μ B hBij hSymm).mpr hInv⟩,
    fun ⟨hSymm, hInv⟩ ↦
      ⟨hA, hSymm, hBij, (isInvariantTensor_bilinTensor_iff μ B hBij hSymm).mp hInv⟩⟩

end InvariantTensors

/-! ### 4. Manin triples and double constructions of commutative Frobenius algebras -/

section ManinTriples

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A *Manin triple of left-Alia algebras* consists of left-Alia algebra structures `μA` on `A`,
`μDual` on `Module.Dual R A`, and `μd` on `A × Module.Dual R A` containing `A × {0}` and
`{0} × Module.Dual R A` as left-Alia subalgebras with `doublePairing R A` invariant. -/
@[expose] def IsManinTriple (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) : Prop :=
  IsLeftAlia μA ∧ IsLeftAlia μDual ∧ IsLeftAlia μd ∧
    (∀ x y : A, μd (x, 0) (y, 0) = (μA x y, 0)) ∧
    (∀ a b : Module.Dual R A, μd (0, a) (0, b) = (0, μDual a b)) ∧
    IsInvariantBilin μd (doublePairing R A)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsManinTriple`. -/
theorem isManinTriple_def (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) :
    IsManinTriple μA μDual μd ↔
      IsLeftAlia μA ∧ IsLeftAlia μDual ∧ IsLeftAlia μd ∧
        (∀ x y : A, μd (x, 0) (y, 0) = (μA x y, 0)) ∧
        (∀ a b : Module.Dual R A, μd (0, a) (0, b) = (0, μDual a b)) ∧
        IsInvariantBilin μd (doublePairing R A) := Iff.rfl

@[grind =] theorem isManinTriple_iff (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) :
    IsManinTriple μA μDual μd ↔
      IsLeftAlia μA ∧ IsLeftAlia μDual ∧ IsLeftAlia μd ∧
        (∀ x y : A, μd (x, 0) (y, 0) = (μA x y, 0)) ∧
        (∀ a b : Module.Dual R A, μd (0, a) (0, b) = (0, μDual a b)) ∧
        IsInvariantBilin μd (doublePairing R A) := Iff.rfl

/-- On a reflexive `R`-module `A`, `IsManinTriple` is equivalent to `(A × Module.Dual R A, μd)`
being a quadratic left-Alia algebra under `doublePairing R A` extending `μA` and `μDual`. -/
theorem isManinTriple_iff_isQuadraticLeftAlia [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)) :
    IsManinTriple μA μDual μd ↔
      IsLeftAlia μA ∧ IsLeftAlia μDual ∧ IsQuadraticLeftAlia μd (doublePairing R A) ∧
        (∀ x y : A, μd (x, 0) (y, 0) = (μA x y, 0)) ∧
        (∀ a b : Module.Dual R A, μd (0, a) (0, b) = (0, μDual a b)) := by
  rw [isManinTriple_iff, isQuadraticLeftAlia_iff]
  refine ⟨fun ⟨hA, hD, hd, h1, h2, hI⟩ ↦ ⟨hA, hD, ⟨hd, isSymm_doublePairing R A,
      bijective_doublePairing R A, hI⟩, h1, h2⟩,
    fun ⟨hA, hD, ⟨hd, _, _, hI⟩, h1, h2⟩ ↦ ⟨hA, hD, hd, h1, h2, hI⟩⟩

/-- **Double construction of commutative Frobenius algebras**: any commutative associative bilinear
product `mulD` on `A × Module.Dual R A` restricting to `mulA` and `mulDual` with
`doublePairing R A` invariant induces a Manin triple of left-Alia algebras for all
`P, Q : A →ₗ[R] A`. -/
theorem isManinTriple_doubleCommFrobenius
    (mulA : A →ₗ[R] A →ₗ[R] A)
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (mulD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A))
    (hComm : ∀ u v, mulD u v = mulD v u) (hAssoc : ∀ u v w, mulD (mulD u v) w = mulD u (mulD v w))
    (hSubA : ∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0))
    (hSubDual : ∀ a b : Module.Dual R A, mulD (0, a) (0, b) = (0, mulDual a b))
    (hFrob : ∀ u v w, doublePairing R A (mulD u v) w = doublePairing R A u (mulD v w))
    (P Q : A →ₗ[R] A) :
    IsManinTriple (assocSpecialBracket mulA P (-Q))
      (assocSpecialBracket mulDual Q.dualMap (-P.dualMap))
      (assocSpecialBracket mulD (P.prodMap Q.dualMap) (-(Q.prodMap P.dualMap))) := by
  have hCommA : ∀ x y : A, mulA x y = mulA y x := fun x y ↦
    congrArg Prod.fst ((hSubA x y).symm.trans ((hComm (x, 0) (y, 0)).trans (hSubA y x)))
  have hAssocA : ∀ x y z : A, mulA (mulA x y) z = mulA x (mulA y z) := fun x y z ↦
    congrArg Prod.fst (by have h := hAssoc (x, 0) (y, 0) (z, 0); simpa only [hSubA] using h)
  have hCommD : ∀ a b : Module.Dual R A, mulDual a b = mulDual b a := fun a b ↦
    congrArg Prod.snd ((hSubDual a b).symm.trans ((hComm (0, a) (0, b)).trans (hSubDual b a)))
  have hAssocD : ∀ a b c : Module.Dual R A, mulDual (mulDual a b) c = mulDual a (mulDual b c) :=
    fun a b c ↦ congrArg Prod.snd (by
      have h := hAssoc (0, a) (0, b) (0, c); simpa only [hSubDual] using h)
  have hAdj : ∀ u v, doublePairing R A ((Q.prodMap P.dualMap) u) v =
      doublePairing R A u ((P.prodMap Q.dualMap) v) := fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
    simp only [LinearMap.prodMap_apply, doublePairing_apply, LinearMap.dualMap_apply, add_comm]
  refine ⟨isLeftAlia_assocSpecialBracket mulA hCommA hAssocA P (-Q),
    isLeftAlia_assocSpecialBracket mulDual hCommD hAssocD Q.dualMap (-P.dualMap),
    isLeftAlia_assocSpecialBracket mulD hComm hAssoc _ _,
    fun x y ↦ by simp [assocSpecialBracket_apply, hSubA],
    fun a b ↦ by simp [assocSpecialBracket_apply, hSubDual],
    isInvariantBilin_assocSpecialBracket_adjoint mulD hComm (doublePairing R A) hFrob _ _ hAdj⟩

/-- Reflexive specialization of `isManinTriple_doubleCommFrobenius` parameterized directly by
`P : A →ₗ[R] A` and `QDual : Module.Dual R A →ₗ[R] Module.Dual R A`. -/
theorem isManinTriple_doubleCommFrobenius_of_isReflexive [Module.IsReflexive R A]
    (mulA : A →ₗ[R] A →ₗ[R] A)
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (mulD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A))
    (hComm : ∀ u v, mulD u v = mulD v u) (hAssoc : ∀ u v w, mulD (mulD u v) w = mulD u (mulD v w))
    (hSubA : ∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0))
    (hSubDual : ∀ a b : Module.Dual R A, mulD (0, a) (0, b) = (0, mulDual a b))
    (hFrob : ∀ u v w, doublePairing R A (mulD u v) w = doublePairing R A u (mulD v w))
    (P : A →ₗ[R] A) (QDual : Module.Dual R A →ₗ[R] Module.Dual R A) :
    let Q : A →ₗ[R] A := (Module.evalEquiv R A).symm.toLinearMap ∘ₗ
      QDual.dualMap ∘ₗ (Module.evalEquiv R A).toLinearMap
    IsManinTriple (assocSpecialBracket mulA P (-Q))
      (assocSpecialBracket mulDual QDual (-P.dualMap))
      (assocSpecialBracket mulD (P.prodMap QDual) (-(Q.prodMap P.dualMap))) := by
  intro Q
  have hQ : Q.dualMap = QDual := by
    ext a x
    simp only [Q, LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.apply_evalEquiv_symm_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]
  rw [← hQ]
  exact isManinTriple_doubleCommFrobenius mulA mulDual mulD hComm hAssoc hSubA hSubDual hFrob P Q

/-- The canonical coadjoint matched-pair bracket on `A × Module.Dual R A` when `A` is reflexive. -/
@[expose] noncomputable def coadjointDoubleBracket [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) :=
  matchedPairBracket μA μDual (negDualMap (leftMul μA))
    (negDualMap (leftMul μA) - negDualMap (rightMul μA))
    (evalDualAction (leftMul μDual))
    (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual))

/-- Definitional unfolding of `PaperLib.LeftAlia.coadjointDoubleBracket`. -/
theorem coadjointDoubleBracket_def [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    coadjointDoubleBracket μA μDual =
      matchedPairBracket μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) := rfl

@[simp, grind =] theorem coadjointDoubleBracket_apply [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (x y : A) (a b : Module.Dual R A) :
    coadjointDoubleBracket μA μDual (x, a) (y, b) =
      (μA x y + evalDualAction (leftMul μDual) a y +
          (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) b x,
        μDual a b + negDualMap (leftMul μA) x b +
          (negDualMap (leftMul μA) - negDualMap (rightMul μA)) y a) := rfl

/-- On any reflexive `R`-module `A`, `doublePairing R A` is unconditionally invariant for
`coadjointDoubleBracket μA μDual`. -/
theorem isInvariantBilin_coadjointDoubleBracket [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    (μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    IsInvariantBilin (coadjointDoubleBracket μA μDual) (doublePairing R A) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
  simp only [coadjointDoubleBracket_apply, doublePairing_apply, Prod.mk_sub_mk, map_sub,
    map_add, LinearMap.add_apply, LinearMap.sub_apply, apply_evalDualAction, leftMul_apply,
    rightMul_apply, negDualMap_apply]
  abel

/-- **Uniqueness of Manin-triple brackets**: on a reflexive `R`-module `A`, any Manin triple
bracket `μd` extending `μA` and `μDual` coincides with `coadjointDoubleBracket μA μDual`. -/
theorem eq_coadjointDoubleBracket_of_isManinTriple [Module.IsReflexive R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (hM : IsManinTriple μA μDual μd) :
    μd = coadjointDoubleBracket μA μDual := by
  rcases hM with ⟨_, _, _, hSubA, hSubDual, hInv⟩
  have hpair : ∀ u v : A × Module.Dual R A,
      (∀ w, doublePairing R A u w = doublePairing R A v w) → u = v := fun u v h ↦
    (bijective_doublePairing R A).injective (LinearMap.ext h)
  have hsplit : ∀ p : A × Module.Dual R A, p = (p.1, 0) + (0, p.2) := fun p ↦
    Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  have h10_01 : ∀ x b, μd (x, 0) (0, b) = coadjointDoubleBracket μA μDual (x, 0) (0, b) :=
    fun x b ↦ hpair _ _ fun w ↦ by
      rw [hsplit w, map_add, map_add]
      have hL : doublePairing R A (μd (x, 0) (0, b)) (w.1, 0) =
          doublePairing R A (coadjointDoubleBracket μA μDual (x, 0) (0, b)) (w.1, 0) := by
        rw [eq_neg_of_add_eq_zero_left
          (hInv.skew_second (isSymm_doublePairing R A) (x, 0) (0, b) (w.1, 0)), hSubA]
        simp [doublePairing_apply, negDualMap_apply]
      have hR : doublePairing R A (μd (x, 0) (0, b)) (0, w.2) =
          doublePairing R A (coadjointDoubleBracket μA μDual (x, 0) (0, b)) (0, w.2) := by
        rw [hInv (x, 0) (0, b) (0, w.2), hSubDual, hSubDual]
        simp [doublePairing_apply, apply_evalDualAction]; abel
      rw [hL, hR]
  have h01_10 : ∀ a y, μd (0, a) (y, 0) = coadjointDoubleBracket μA μDual (0, a) (y, 0) :=
    fun a y ↦ hpair _ _ fun w ↦ by
      rw [hsplit w, map_add, map_add]
      have hL : doublePairing R A (μd (0, a) (y, 0)) (w.1, 0) =
          doublePairing R A (coadjointDoubleBracket μA μDual (0, a) (y, 0)) (w.1, 0) := by
        rw [hInv (0, a) (y, 0) (w.1, 0), hSubA, hSubA]
        simp [doublePairing_apply, negDualMap_apply]; abel
      have hR : doublePairing R A (μd (0, a) (y, 0)) (0, w.2) =
          doublePairing R A (coadjointDoubleBracket μA μDual (0, a) (y, 0)) (0, w.2) := by
        rw [eq_neg_of_add_eq_zero_left
          (hInv.skew_second (isSymm_doublePairing R A) (0, a) (y, 0) (0, w.2)), hSubDual]
        simp [doublePairing_apply, apply_evalDualAction]
      rw [hL, hR]
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [hsplit u, hsplit v]
  simp only [map_add, LinearMap.add_apply, hSubA, hSubDual, h10_01, h01_10,
    coadjointDoubleBracket_def, matchedPairBracket_inl_inl, matchedPairBracket_inr_inr]

/-- On a reflexive `R`-module `A`, `coadjointDoubleBracket μA μDual` defines a Manin triple if and
only if the coadjoint data form a matched pair of left-Alia algebras. -/
theorem isManinTriple_coadjointDoubleBracket_iff [Module.IsReflexive R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual) :
    IsManinTriple μA μDual (coadjointDoubleBracket μA μDual) ↔
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) := by
  rw [isManinTriple_iff, isMatchedPair_iff, ← coadjointDoubleBracket_def]
  refine ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hA, hDual, h, fun x y ↦ ?_, fun a b ↦ ?_,
    isInvariantBilin_coadjointDoubleBracket μA μDual⟩⟩
  · rw [coadjointDoubleBracket_def, matchedPairBracket_inl_inl]
  · rw [coadjointDoubleBracket_def, matchedPairBracket_inr_inr]

/-- **Manin-triple / matched-pair equivalence**: on a reflexive `R`-module `A`, for left-Alia
algebras `(A, μA)` and `(Module.Dual R A, μDual)`, a Manin triple exists if and only if the
coadjoint data form a matched pair of left-Alia algebras. -/
theorem exists_isManinTriple_iff_isMatchedPair [Module.IsReflexive R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual) :
    (∃ μd, IsManinTriple μA μDual μd) ↔
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) := by
  refine ⟨fun ⟨μd, hM⟩ ↦ ?_, fun hmp ↦ ⟨coadjointDoubleBracket μA μDual,
    (isManinTriple_coadjointDoubleBracket_iff hA hDual).mpr hmp⟩⟩
  rw [eq_coadjointDoubleBracket_of_isManinTriple hM] at hM
  exact (isManinTriple_coadjointDoubleBracket_iff hA hDual).mp hM

end ManinTriples

/-! ### 5. Equivalence of Manin triples, coadjoint matched pairs, and left-Alia bialgebras -/

section Equivalence

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma negDualMap_rightMul_apply (μ : A →ₗ[R] A →ₗ[R] A) (x : A)
    (a : Module.Dual R A) : negDualMap (rightMul μ) x a = -((rightMul μ x).dualMap a) := by
  ext z; simp only [negDualMap_apply, rightMul_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]

private lemma pairTensor2_bialgebraCompatExpr_of_dualBracket (μA : A →ₗ[R] A →ₗ[R] A)
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hδ : dualBracket δ = μDual)
    (a b : Module.Dual R A) (x y : A) :
    pairTensor2 a b (bialgebraCompatExpr μA δ x y) =
      μDual b a (μA x y - μA y x) - μDual a b (μA x y - μA y x) +
        μDual ((rightMul μA x).dualMap b) a y - μDual ((rightMul μA x).dualMap a) b y -
        μDual ((rightMul μA y).dualMap b) a x + μDual ((rightMul μA y).dualMap a) b x := by
  rw [pairTensor2_bialgebraCompatExpr]
  have hpair : ∀ p q z, pairTensor2 p q (δ z) = μDual p q z := fun p q z ↦ by
    rw [← dualBracket_apply δ p q z, hδ]
  simp only [hδ, hpair]

private lemma compatLeft_eval_eq_pairTensor2 [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hδ : dualBracket δ = μDual)
    (x y : A) (a b : Module.Dual R A) :
    b ((evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) a (μA x y - μA y x) -
      (μA (evalDualAction (rightMul μDual) a y) x + μA (-evalDualAction (rightMul μDual) a x) y +
        evalDualAction (leftMul μDual) (-negDualMap (rightMul μA) y a) x +
        evalDualAction (leftMul μDual) (negDualMap (rightMul μA) x a) y)) =
      pairTensor2 a b (bialgebraCompatExpr μA δ x y) := by
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, negDualMap_rightMul_apply, neg_neg,
    map_sub, map_add, map_neg, apply_evalDualAction, leftMul_apply, rightMul_apply]
  have h1 : b (μA (evalDualAction (rightMul μDual) a y) x) =
      -(μDual ((rightMul μA x).dualMap b) a y) := by
    change ((rightMul μA x).dualMap b) (evalDualAction (rightMul μDual) a y) = _
    rw [apply_evalDualAction, rightMul_apply]
  have h2 : b (μA (evalDualAction (rightMul μDual) a x) y) =
      -(μDual ((rightMul μA y).dualMap b) a x) := by
    change ((rightMul μA y).dualMap b) (evalDualAction (rightMul μDual) a x) = _
    rw [apply_evalDualAction, rightMul_apply]
  rw [h1, h2, pairTensor2_bialgebraCompatExpr_of_dualBracket μA hδ]
  simp only [map_sub]; abel

private lemma compatRight_eval_eq_pairTensor2 [Module.IsReflexive R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hδ : dualBracket δ = μDual)
    (a b : Module.Dual R A) (x y : A) :
    ((negDualMap (leftMul μA) - negDualMap (rightMul μA)) x (μDual a b - μDual b a) -
      (μDual (negDualMap (rightMul μA) x b) a + μDual (-negDualMap (rightMul μA) x a) b +
        negDualMap (leftMul μA) (-evalDualAction (rightMul μDual) b x) a +
        negDualMap (leftMul μA) (evalDualAction (rightMul μDual) a x) b)) y =
      pairTensor2 a b (bialgebraCompatExpr μA δ x y) := by
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply, negDualMap_apply,
    leftMul_apply, map_neg, negDualMap_rightMul_apply, neg_neg, LinearMap.dualMap_apply,
    rightMul_apply]
  have h1 : a (μA (evalDualAction (rightMul μDual) b x) y) =
      -(μDual ((rightMul μA y).dualMap a) b x) := by
    change ((rightMul μA y).dualMap a) (evalDualAction (rightMul μDual) b x) = _
    rw [apply_evalDualAction, rightMul_apply]
  have h2 : b (μA (evalDualAction (rightMul μDual) a x) y) =
      -(μDual ((rightMul μA y).dualMap b) a x) := by
    change ((rightMul μA y).dualMap b) (evalDualAction (rightMul μDual) a x) = _
    rw [apply_evalDualAction, rightMul_apply]
  rw [h1, h2, pairTensor2_bialgebraCompatExpr_of_dualBracket μA hδ]
  simp only [map_sub]; abel

/-- Equivalence between `IsBialgebraCompat μA δ` and the first coadjoint matched-pair
compatibility condition `IsMatchedPairCompat μA ...`. -/
theorem isBialgebraCompat_iff_isMatchedPairCompat_left [Module.Free R A] [Module.Finite R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hδ : dualBracket δ = μDual) :
    IsBialgebraCompat μA δ ↔
      IsMatchedPairCompat μA (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) := by
  rw [isBialgebraCompat_iff, isMatchedPairCompat_iff]
  simp only [sub_sub_cancel, sub_sub_cancel_left, LinearMap.neg_apply]
  refine ⟨fun h x y a ↦ sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff R _).mp fun b ↦ ?_),
    fun h x y ↦ eq_zero_of_forall_pairTensor2_eq_zero fun a b ↦ ?_⟩
  · rw [compatLeft_eval_eq_pairTensor2 μA hδ, h x y, map_zero]
  · rw [← compatLeft_eval_eq_pairTensor2 μA hδ, sub_eq_zero.mpr (h x y a), map_zero]

/-- Equivalence between `IsBialgebraCompat μA δ` and the second coadjoint matched-pair
compatibility condition `IsMatchedPairCompat μDual ...`. -/
theorem isBialgebraCompat_iff_isMatchedPairCompat_right [Module.Free R A] [Module.Finite R A]
    (μA : A →ₗ[R] A →ₗ[R] A)
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hδ : dualBracket δ = μDual) :
    IsBialgebraCompat μA δ ↔
      IsMatchedPairCompat μDual (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual))
        (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA)) := by
  rw [isBialgebraCompat_iff, isMatchedPairCompat_iff]
  simp only [sub_sub_cancel, sub_sub_cancel_left, LinearMap.neg_apply]
  refine ⟨fun h a b x ↦ sub_eq_zero.mp (LinearMap.ext fun y ↦ ?_),
    fun h x y ↦ eq_zero_of_forall_pairTensor2_eq_zero fun a b ↦ ?_⟩
  · rw [LinearMap.zero_apply, compatRight_eval_eq_pairTensor2 μA hδ, h x y, map_zero]
  · rw [← compatRight_eval_eq_pairTensor2 μA hδ, sub_eq_zero.mpr (h a b x), LinearMap.zero_apply]

/-- For left-Alia algebras `(A, μA)` and `(Module.Dual R A, μDual)` on a finitely generated free
`R`-module `A` with `dualBracket δ = μDual`, the coadjoint data form a matched pair if and only
if `(A, μA, δ)` is a left-Alia bialgebra. -/
theorem isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket
    [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual)
    (hδ : dualBracket δ = μDual) :
    IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) ↔
      IsLeftAliaBialgebra μA δ := by
  rw [isMatchedPair_iff_reps_and_compat hA hDual, isLeftAliaBialgebra_iff,
    ← isBialgebraCompat_iff_isMatchedPairCompat_left μA hδ,
    ← isBialgebraCompat_iff_isMatchedPairCompat_right μA hδ]
  have hco : IsLeftAliaCoalgebra δ :=
    (isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket δ).mpr (hδ ▸ hDual)
  refine ⟨fun ⟨_, _, hc, _⟩ ↦ ⟨hA, hco, hc⟩, fun ⟨_, _, hc⟩ ↦
    ⟨hA.isRepresentation_coadjoint, hDual.isRepresentation_coadjoint_evalDualAction, hc, hc⟩⟩

/-- Canonical specialization of `isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket` to
`δ = dualComul μDual`. -/
theorem isMatchedPair_coadjoint_iff_isLeftAliaBialgebra
    [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual) :
    IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) ↔
      IsLeftAliaBialgebra μA (dualComul μDual) :=
  isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket hA hDual
    (dualBracket_dualComul μDual)

/-- Coalgebra-first formulation of `isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket`
for `(A, μA)` and a left-Alia coalgebra `(A, δ)`. -/
theorem isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_dualBracket
    [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A}
    (hA : IsLeftAlia μA) (hδ : IsLeftAliaCoalgebra δ) :
    IsMatchedPair μA (dualBracket δ) (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul (dualBracket δ)))
        (evalDualAction (leftMul (dualBracket δ)) -
          evalDualAction (rightMul (dualBracket δ))) ↔
      IsLeftAliaBialgebra μA δ :=
  isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket hA
    hδ.isLeftAlia_dualBracket rfl

/-- General `dualBracket δ = μDual` four-way equivalence (`List.TFAE`) among existence of a Manin
triple, `coadjointDoubleBracket`, the coadjoint matched pair, and `IsLeftAliaBialgebra μA δ`. -/
theorem maninTriple_matchedPair_bialgebra_tfae_of_dualBracket
    [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual)
    (hδ : dualBracket δ = μDual) :
    [∃ μd, IsManinTriple μA μDual μd,
      IsManinTriple μA μDual (coadjointDoubleBracket μA μDual),
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)),
      IsLeftAliaBialgebra μA δ].TFAE := by
  tfae_have 1 ↔ 3 := exists_isManinTriple_iff_isMatchedPair hA hDual
  tfae_have 2 ↔ 3 := isManinTriple_coadjointDoubleBracket_iff hA hDual
  tfae_have 3 ↔ 4 := isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket hA hDual hδ
  tfae_finish

/-- Four-way equivalence (`List.TFAE`) among existence of a Manin triple,
`coadjointDoubleBracket` forming a Manin triple, the coadjoint matched pair, and the left-Alia
bialgebra `(A, μA, dualComul μDual)`. -/
theorem maninTriple_matchedPair_bialgebra_tfae [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual) :
    [∃ μd, IsManinTriple μA μDual μd,
      IsManinTriple μA μDual (coadjointDoubleBracket μA μDual),
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)),
      IsLeftAliaBialgebra μA (dualComul μDual)].TFAE :=
  maninTriple_matchedPair_bialgebra_tfae_of_dualBracket hA hDual (dualBracket_dualComul μDual)

end Equivalence

/-! ### 6. Concrete 3-dimensional witnesses and sharpness checks over `ℚ` -/

section Witnesses

private def e₀Rat : Fin 3 → ℚ := Pi.single (0 : Fin 3) (1 : ℚ)

private def e₁Rat : Fin 3 → ℚ := Pi.single (1 : Fin 3) (1 : ℚ)

/-- On `Fin 3 → ℚ`, `dualBracket witnessComulRat` satisfies `[e₀*, e₀*]_{A*} = e₀*`. -/
theorem dualBracket_witnessComulRat_proj_zero :
    dualBracket witnessComulRat (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3)) =
      LinearMap.proj (0 : Fin 3) := by
  ext x; simp [dualBracket_apply, witnessComulRat_apply, mul_one]

/-- `dualBracket witnessComulRat` is nonzero. -/
theorem dualBracket_witnessComulRat_ne_zero : dualBracket witnessComulRat ≠ 0 := by
  intro h
  have hp := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h
    (LinearMap.proj (0 : Fin 3))) (LinearMap.proj (0 : Fin 3))) e₀Rat
  rw [dualBracket_witnessComulRat_proj_zero] at hp
  simp [e₀Rat] at hp

/-- `dualBracket witnessComulRat` defines a left-Alia algebra on `Module.Dual ℚ (Fin 3 → ℚ)`. -/
theorem isLeftAlia_dualBracket_witnessComulRat : IsLeftAlia (dualBracket witnessComulRat) :=
  isLeftAliaCoalgebra_witnessComulRat.isLeftAlia_dualBracket

/-- Positive 3D witness: the coadjoint matched pair for `(witnessBracketRat, witnessComulRat)`
satisfies `IsMatchedPair`. -/
theorem isMatchedPair_coadjoint_witnessRat :
    IsMatchedPair witnessBracketRat (dualBracket witnessComulRat)
      (negDualMap (leftMul witnessBracketRat))
      (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat))
      (evalDualAction (leftMul (dualBracket witnessComulRat)))
      (evalDualAction (leftMul (dualBracket witnessComulRat)) -
        evalDualAction (rightMul (dualBracket witnessComulRat))) :=
  (isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_dualBracket
    isLeftAlia_witnessBracketRat isLeftAliaCoalgebra_witnessComulRat).mpr
    isLeftAliaBialgebra_witnessRat

/-- Positive 3D witness: `coadjointDoubleBracket` defines a Manin triple for
`(witnessBracketRat, dualBracket witnessComulRat)`. -/
theorem isManinTriple_coadjoint_witnessRat :
    IsManinTriple witnessBracketRat (dualBracket witnessComulRat)
      (coadjointDoubleBracket witnessBracketRat (dualBracket witnessComulRat)) :=
  (isManinTriple_coadjointDoubleBracket_iff isLeftAlia_witnessBracketRat
    isLeftAlia_dualBracket_witnessComulRat).mpr isMatchedPair_coadjoint_witnessRat

/-- Positive 3D witness: `coadjointDoubleBracket` gives a quadratic left-Alia algebra on
`(Fin 3 → ℚ) × Module.Dual ℚ (Fin 3 → ℚ)`. -/
theorem isQuadraticLeftAlia_coadjoint_witnessRat :
    IsQuadraticLeftAlia (coadjointDoubleBracket witnessBracketRat (dualBracket witnessComulRat))
      (doublePairing ℚ (Fin 3 → ℚ)) :=
  ((isManinTriple_iff_isQuadraticLeftAlia witnessBracketRat (dualBracket witnessComulRat)
    (coadjointDoubleBracket witnessBracketRat (dualBracket witnessComulRat))).mp
    isManinTriple_coadjoint_witnessRat).2.2.1

/-- Positive 3D witness: there exists a Manin triple for
`(witnessBracketRat, dualBracket witnessComulRat)`. -/
theorem exists_isManinTriple_witnessRat :
    ∃ μd, IsManinTriple witnessBracketRat (dualBracket witnessComulRat) μd :=
  ⟨coadjointDoubleBracket witnessBracketRat (dualBracket witnessComulRat),
    isManinTriple_coadjoint_witnessRat⟩

/-- Positive 6D quadratic witness: the coadjoint semi-direct product of `witnessBracketRat` with
`doublePairing ℚ (Fin 3 → ℚ)` is a quadratic left-Alia algebra. -/
theorem isQuadraticLeftAlia_semidirect_coadjoint_witnessRat :
    IsQuadraticLeftAlia
      (semidirectBracket witnessBracketRat (negDualMap (leftMul witnessBracketRat))
        (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat)))
      (doublePairing ℚ (Fin 3 → ℚ)) :=
  isLeftAlia_witnessBracketRat.isQuadraticLeftAlia_semidirect_coadjoint

/-- The tensor associated to `doublePairing ℚ (Fin 3 → ℚ)` is invariant for the coadjoint
semi-direct product of `witnessBracketRat`. -/
theorem isInvariantTensor_semidirect_coadjoint_witnessRat :
    IsInvariantTensor
      (semidirectBracket witnessBracketRat (negDualMap (leftMul witnessBracketRat))
        (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat)))
      (bilinTensor (doublePairing ℚ (Fin 3 → ℚ)) (bijective_doublePairing ℚ (Fin 3 → ℚ))) :=
  ((isQuadraticLeftAlia_iff_tensorSwap_and_isInvariantTensor
    isLeftAlia_witnessBracketRat.isQuadraticLeftAlia_semidirect_coadjoint.isLeftAlia
    (doublePairing ℚ (Fin 3 → ℚ)) (bijective_doublePairing ℚ (Fin 3 → ℚ))).mp
    isQuadraticLeftAlia_semidirect_coadjoint_witnessRat).2

/-- Negative witness: `(witnessBracketRat, dualBracket incompatComulRat)` fails the coadjoint
matched-pair condition. -/
theorem not_isMatchedPair_coadjoint_incompatRat :
    ¬ IsMatchedPair witnessBracketRat (dualBracket incompatComulRat)
      (negDualMap (leftMul witnessBracketRat))
      (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat))
      (evalDualAction (leftMul (dualBracket incompatComulRat)))
      (evalDualAction (leftMul (dualBracket incompatComulRat)) -
        evalDualAction (rightMul (dualBracket incompatComulRat))) := by
  rw [isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_dualBracket
    isLeftAlia_witnessBracketRat isLeftAliaCoalgebra_incompatComulRat]
  exact not_isLeftAliaBialgebra_incompatRat

/-- Negative witness: `coadjointDoubleBracket` for
`(witnessBracketRat, dualBracket incompatComulRat)` fails `IsManinTriple`. -/
theorem not_isManinTriple_coadjoint_incompatRat :
    ¬ IsManinTriple witnessBracketRat (dualBracket incompatComulRat)
      (coadjointDoubleBracket witnessBracketRat (dualBracket incompatComulRat)) := by
  rw [isManinTriple_coadjointDoubleBracket_iff isLeftAlia_witnessBracketRat
    isLeftAliaCoalgebra_incompatComulRat.isLeftAlia_dualBracket]
  exact not_isMatchedPair_coadjoint_incompatRat

/-- Negative witness: no Manin triple exists for
`(witnessBracketRat, dualBracket incompatComulRat)`. -/
theorem not_exists_isManinTriple_incompatRat :
    ¬ ∃ μd, IsManinTriple witnessBracketRat (dualBracket incompatComulRat) μd := by
  rw [exists_isManinTriple_iff_isMatchedPair isLeftAlia_witnessBracketRat
    isLeftAliaCoalgebra_incompatComulRat.isLeftAlia_dualBracket]
  exact not_isMatchedPair_coadjoint_incompatRat

/-- The standard Euclidean dot product on `Fin 3 → ℚ` as a bilinear form. -/
@[expose] def dotBilinRat : LinearMap.BilinForm ℚ (Fin 3 → ℚ) := dotDualEquivRat.toLinearMap

/-- Definitional unfolding of `PaperLib.LeftAlia.dotBilinRat`. -/
theorem dotBilinRat_def : dotBilinRat = dotDualEquivRat.toLinearMap := rfl

@[simp, grind =] theorem dotBilinRat_apply (x y : Fin 3 → ℚ) :
    dotBilinRat x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl

/-- `dotBilinRat` is symmetric. -/
theorem isSymm_dotBilinRat : dotBilinRat.IsSymm :=
  ⟨fun _ _ ↦ by simp only [dotBilinRat_apply]; ring⟩

/-- `dotBilinRat` is bijective. -/
theorem bijective_dotBilinRat : Function.Bijective dotBilinRat := dotDualEquivRat.bijective

/-- `dotBilinRat` is symmetric and bijective, yet not invariant for `witnessBracketRat`. -/
theorem not_isInvariantBilin_witnessBracketRat_dotBilinRat :
    ¬ IsInvariantBilin witnessBracketRat dotBilinRat := by
  intro h; have h1 := h e₁Rat e₁Rat e₀Rat; simp [e₀Rat, e₁Rat] at h1; norm_num at h1

/-- `(Fin 3 → ℚ, witnessBracketRat, dotBilinRat)` is not a quadratic left-Alia algebra. -/
theorem not_isQuadraticLeftAlia_witnessBracketRat_dotBilinRat :
    ¬ IsQuadraticLeftAlia witnessBracketRat dotBilinRat :=
  fun h ↦ not_isInvariantBilin_witnessBracketRat_dotBilinRat h.isInvariantBilin

/-- `bilinTensor dotBilinRat bijective_dotBilinRat` is symmetric yet fails `IsInvariantTensor`
for `witnessBracketRat`. -/
theorem not_isInvariantTensor_witnessBracketRat_dotBilinRat :
    tensorSwap ℚ (Fin 3 → ℚ) (bilinTensor dotBilinRat bijective_dotBilinRat) =
        bilinTensor dotBilinRat bijective_dotBilinRat ∧
      ¬ IsInvariantTensor witnessBracketRat (bilinTensor dotBilinRat bijective_dotBilinRat) := by
  refine ⟨(tensorSwap_bilinTensor_eq_self_iff dotBilinRat bijective_dotBilinRat).mpr
      isSymm_dotBilinRat, ?_⟩
  rw [isInvariantTensor_bilinTensor_iff witnessBracketRat dotBilinRat bijective_dotBilinRat
    isSymm_dotBilinRat]
  exact not_isInvariantBilin_witnessBracketRat_dotBilinRat

end Witnesses

end PaperLib.LeftAlia
