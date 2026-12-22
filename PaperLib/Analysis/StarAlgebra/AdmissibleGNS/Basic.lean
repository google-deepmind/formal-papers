/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Algebra.Star.StarPolynomial
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded

import TauCeti.Algebra.Star.Basic
import TauCeti.Analysis.StarAlgebra.CauchySchwarz

/-!
# Hilbert-Admissible Positive Functionals, Polarization, and GNS Uniqueness

Extending `TauCeti.Analysis.StarAlgebra.GNS.Basic` and `TauCeti.Analysis.StarAlgebra.GNS.Bounded`,
this module develops convex-cone operations (`conj`) and square domination (`le_def`) on
`TauCeti.StarPositiveFunctional`, non-unital failure of antisymmetry (`ZeroMulComplex`) versus
unital polarization (`four_smul_eq_sum_star_mul_self`, `ext_star_mul_self`, `norm_apply_sq_le`,
`apply_one_nonneg`), Hilbert admissibility (`IsAdmissible`, `IsAdmissibleQuasiState`,
`IsAdmissibleState`) with the unbounded moment witness `geomStarPositiveFunctional` on
`TauCeti.StarPolynomial ℂ Unit`, and unitary uniqueness of cyclic bounded GNS realizations
(`gnsUnitaryEquiv`, `existsUnique_gnsUnitaryEquiv`).

## Main declarations

* `TauCeti.StarPositiveFunctional.conj`, `TauCeti.StarPositiveFunctional.ZeroMulComplex`,
  `TauCeti.StarPositiveFunctional.four_smul_eq_sum_star_mul_self`,
  `TauCeti.StarPositiveFunctional.ext_star_mul_self`,
  `TauCeti.StarPositiveFunctional.norm_apply_sq_le`: cone, compression, order, and polarization.
* `TauCeti.StarPositiveFunctional.IsAdmissible`, `TauCeti.StarPositiveFunctional.IsAdmissibleState`,
  `TauCeti.StarPositiveFunctional.IsAdmissibleQuasiState`, `TauCeti.StarPositiveFunctional.IsPure`,
  `TauCeti.StarPositiveFunctional.geomStarPositiveFunctional`: admissibility, states, purity, and
  separation on `TauCeti.StarPolynomial ℂ Unit`.
* `TauCeti.StarPositiveFunctional.gnsUnitaryEquiv`,
  `TauCeti.StarPositiveFunctional.existsUnique_gnsUnitaryEquiv`: unitary uniqueness of GNS.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProduct InnerProductSpace NNReal

namespace TauCeti.StarPositiveFunctional

section NonUnitalCone
variable {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A]

/-- The zero positive linear functional on a complex $*$-algebra. -/
instance instZero : Zero (StarPositiveFunctional A) where zero := ⟨0, fun _ ↦ le_rfl⟩

/-- Pointwise evaluation of the zero positive linear functional. -/
@[simp, grind =] theorem zero_apply (a : A) : (0 : StarPositiveFunctional A) a = 0 := rfl

/-- The underlying linear map of the zero positive functional is `0`. -/
@[simp, grind =] theorem toLinearMap_zero : (0 : StarPositiveFunctional A).toLinearMap = 0 := rfl

/-- Pointwise addition of positive linear functionals on a complex $*$-algebra. -/
instance instAdd : Add (StarPositiveFunctional A) where
  add φ ψ :=
    ⟨φ.toLinearMap + ψ.toLinearMap, fun a ↦ add_nonneg (φ.square_nonneg a) (ψ.square_nonneg a)⟩

/-- Pointwise evaluation of the sum of two positive linear functionals. -/
@[simp, grind =] theorem add_apply (φ ψ : StarPositiveFunctional A) (a : A) :
    (φ + ψ) a = φ a + ψ a := rfl

/-- The underlying linear map of `φ + ψ` is `φ.toLinearMap + ψ.toLinearMap`. -/
@[simp, grind =] theorem toLinearMap_add (φ ψ : StarPositiveFunctional A) :
    (φ + ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl

/-- Natural-number scalar multiplication on `StarPositiveFunctional A`. -/
instance instSMulNat : SMul ℕ (StarPositiveFunctional A) where
  smul n φ := ⟨n • φ.toLinearMap, fun a ↦ nsmul_nonneg (φ.square_nonneg a) n⟩

/-- Pointwise evaluation of natural-number scaling on a positive linear functional. -/
@[simp, grind =] theorem nsmul_apply (n : ℕ) (φ : StarPositiveFunctional A) (a : A) :
    (n • φ) a = n • φ a := rfl

/-- The underlying linear map of `n • φ` is `n • φ.toLinearMap`. -/
@[simp, grind =] theorem toLinearMap_nsmul (n : ℕ) (φ : StarPositiveFunctional A) :
    (n • φ).toLinearMap = n • φ.toLinearMap := rfl

/-- Nonnegative real scaling of positive linear functionals on a complex $*$-algebra. -/
instance instSMulNNReal : SMul ℝ≥0 (StarPositiveFunctional A) where
  smul c φ := ⟨c • φ.toLinearMap, fun a ↦ by
    simpa [NNReal.smul_def, Complex.real_smul] using
      mul_nonneg (Complex.zero_le_real.mpr c.val_nonneg) (φ.square_nonneg a)⟩

/-- Pointwise evaluation of nonnegative real scaling on a positive linear functional. -/
@[simp, grind =] theorem nnreal_smul_apply (c : ℝ≥0) (φ : StarPositiveFunctional A) (a : A) :
    (c • φ) a = c • φ a := rfl

/-- The underlying linear map of `c • φ` (`c : ℝ≥0`) is `c • φ.toLinearMap`. -/
@[simp, grind =] theorem toLinearMap_nnreal_smul (c : ℝ≥0) (φ : StarPositiveFunctional A) :
    (c • φ).toLinearMap = c • φ.toLinearMap := rfl

/-- Positive linear functionals on `A` form an additive commutative monoid. -/
instance instAddCommMonoid : AddCommMonoid (StarPositiveFunctional A) :=
  Function.Injective.addCommMonoid toLinearMap
    (fun _ _ h ↦ ext fun a ↦ LinearMap.congr_fun h a) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Positive linear functionals on `A` form a convex cone (`Module ℝ≥0`). -/
instance instModuleNNReal : Module ℝ≥0 (StarPositiveFunctional A) :=
  Function.Injective.module ℝ≥0 ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ext fun a ↦ LinearMap.congr_fun h a) (fun _ _ ↦ rfl)

/-- Square-domination preorder: `ψ ≤ φ` iff `ψ (star a * a) ≤ φ (star a * a)` for all `a : A`. -/
instance instPreorder : Preorder (StarPositiveFunctional A) where
  le ψ φ := ∀ a : A, ψ (star a * a) ≤ φ (star a * a)
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ a := (h₁ a).trans (h₂ a)

/-- Definitional equality unfolding the square-domination preorder `ψ ≤ φ`. -/
theorem le_def {ψ φ : StarPositiveFunctional A} :
    (ψ ≤ φ) = ∀ a : A, ψ (star a * a) ≤ φ (star a * a) := rfl

/-- Square domination `ψ ≤ φ` holds iff `ψ (star a * a) ≤ φ (star a * a)` for all `a : A`. -/
@[simp, grind =] theorem le_iff {ψ φ : StarPositiveFunctional A} :
    ψ ≤ φ ↔ ∀ a : A, ψ (star a * a) ≤ φ (star a * a) := Iff.rfl

/-- The zero functional is the bottom element for square domination. -/
instance instOrderBot : OrderBot (StarPositiveFunctional A) where
  bot := 0; bot_le φ := φ.square_nonneg

/-- The bottom element of `StarPositiveFunctional A` is `0`. -/
@[simp, grind =] theorem bot_eq_zero : (⊥ : StarPositiveFunctional A) = 0 := rfl

/-- Every positive linear functional dominates `0` in the square-domination preorder. -/
theorem zero_le (φ : StarPositiveFunctional A) : (0 : StarPositiveFunctional A) ≤ φ := bot_le

/-- Square domination `ψ ≤ φ` is equivalent to algebraic positivity of `φ - ψ`. -/
theorem le_iff_sub_nonneg {ψ φ : StarPositiveFunctional A} :
    ψ ≤ φ ↔ ∀ a : A, 0 ≤ (φ.toLinearMap - ψ.toLinearMap) (star a * a) := by
  simp only [le_iff, LinearMap.sub_apply, toLinearMap_apply, sub_nonneg]

/-- Left-addition monotonicity on `StarPositiveFunctional A`. -/
instance instAddLeftMono : AddLeftMono (StarPositiveFunctional A) where
  elim χ _ _ h a := add_le_add_right (h a) (χ (star a * a))

/-- Right-addition monotonicity on `StarPositiveFunctional A`. -/
instance instAddRightMono : AddRightMono (StarPositiveFunctional A) where
  elim χ _ _ h a := add_le_add_left (h a) (χ (star a * a))
end NonUnitalCone

section Compression
variable {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A]

/-- Interior compression `φ.conj x` sending `a ↦ φ (star x * a * x)`. -/
def conj (φ : StarPositiveFunctional A) (x : A) : StarPositiveFunctional A where
  toLinearMap :=
    { toFun a := φ (star x * a * x), map_add' a b := by simp [mul_add, add_mul]
      map_smul' c a := by
        rw [TauCeti.mul_smul_comm_of_starModule, smul_mul_assoc, map_smul, RingHom.id_apply] }
  square_nonneg a := by
    change 0 ≤ φ (star x * (star a * a) * x)
    rw [show star x * (star a * a) * x = star (a * x) * (a * x) by simp [mul_assoc]]
    exact φ.square_nonneg (a * x)

/-- Definitional equality for the underlying linear map of the compressed functional `φ.conj x`. -/
theorem conj_def (φ : StarPositiveFunctional A) (x : A) : (φ.conj x).toLinearMap =
    { toFun := fun a ↦ φ (star x * a * x), map_add' := fun a b ↦ by simp [mul_add, add_mul]
      map_smul' := fun c a ↦ by
        rw [TauCeti.mul_smul_comm_of_starModule, smul_mul_assoc,
          map_smul, RingHom.id_apply] } := rfl

/-- Pointwise evaluation of the compressed functional: `φ.conj x a = φ (star x * a * x)`. -/
@[simp, grind =] theorem conj_apply (φ : StarPositiveFunctional A) (x a : A) :
    φ.conj x a = φ (star x * a * x) := rfl

/-- Compression is contravariant with respect to multiplication:
`φ.conj (x * y) = (φ.conj y).conj x`. -/
theorem conj_mul (φ : StarPositiveFunctional A) (x y : A) : φ.conj (x * y) = (φ.conj y).conj x := by
  ext a; simp [mul_assoc]

/-- Interior compression preserves the square-domination preorder. -/
theorem conj_mono {ψ φ : StarPositiveFunctional A} (h : ψ ≤ φ) (x : A) : ψ.conj x ≤ φ.conj x :=
  fun a ↦ by simpa only [conj_apply, star_mul, mul_assoc] using h (a * x)
end Compression

/-- Complex vector space `ℂ` with zero multiplication `z * w = 0` and complex conjugation. -/
def ZeroMulComplex : Type := ℂ

namespace ZeroMulComplex
/-- Additive group structure on `ZeroMulComplex`. -/
instance instAddCommGroup : AddCommGroup ZeroMulComplex := inferInstanceAs (AddCommGroup ℂ)

/-- Complex vector-space structure on `ZeroMulComplex`. -/
instance instModule : Module ℂ ZeroMulComplex := inferInstanceAs (Module ℂ ℂ)

/-- Nontriviality of `ZeroMulComplex`. -/
instance instNontrivial : Nontrivial ZeroMulComplex := inferInstanceAs (Nontrivial ℂ)

/-- Canonical $\mathbb{C}$-linear identification between `ℂ` and `ZeroMulComplex`. -/
def ofComplex : ℂ ≃ₗ[ℂ] ZeroMulComplex := LinearEquiv.refl ℂ ℂ

/-- Zero multiplication turning `ZeroMulComplex` into a non-unital ring. -/
instance instNonUnitalRing : NonUnitalRing ZeroMulComplex :=
  { instAddCommGroup with
    mul := fun _ _ ↦ 0, left_distrib := fun _ _ _ ↦ (add_zero 0).symm
    right_distrib := fun _ _ _ ↦ (add_zero 0).symm
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl, mul_assoc := fun _ _ _ ↦ rfl }

/-- Complex conjugation as a $*$-ring involution on `ZeroMulComplex`. -/
instance instStarRing : StarRing ZeroMulComplex where
  star z := ofComplex (star (ofComplex.symm z))
  star_involutive z := congrArg ofComplex (star_involutive (ofComplex.symm z))
  star_mul _ _ := by change ofComplex (star (0 : ℂ)) = 0; simp
  star_add z w := by change ofComplex (star (ofComplex.symm z + ofComplex.symm w)) = _; simp

/-- Conjugate-linearity of `star` on `ZeroMulComplex`. -/
instance instStarModule : StarModule ℂ ZeroMulComplex where
  star_smul r a := star_smul (R := ℂ) (A := ℂ) r (ofComplex.symm a)

/-- Scalar tower compatibility on `ZeroMulComplex`. -/
instance instIsScalarTower : IsScalarTower ℂ ZeroMulComplex ZeroMulComplex where
  smul_assoc _ _ _ := (smul_zero _).symm

/-- Multiplication on `ZeroMulComplex` is identically zero. -/
@[simp, grind =] theorem mul_eq_zero (z w : ZeroMulComplex) : z * w = 0 := rfl
end ZeroMulComplex

/-- On `ZeroMulComplex`, $z \mapsto c z$ is positive on squares for every $c \in \mathbb{C}$. -/
def zeroMulFunctional (c : ℂ) : StarPositiveFunctional ZeroMulComplex :=
  ⟨c • ZeroMulComplex.ofComplex.symm.toLinearMap, fun _ ↦ by simp⟩

/-- Pointwise evaluation of `zeroMulFunctional c`. -/
@[simp, grind =] theorem zeroMulFunctional_apply (c : ℂ) (z : ZeroMulComplex) :
    zeroMulFunctional c z = c * ZeroMulComplex.ofComplex.symm z := rfl

/-- Without a unit, square domination fails to be antisymmetric on `[Nontrivial ZeroMulComplex]`. -/
theorem exists_ne_and_le_and_ge_zeroMulComplex :
    ∃ φ₁ φ₂ : StarPositiveFunctional ZeroMulComplex, φ₁ ≠ φ₂ ∧ φ₁ ≤ φ₂ ∧ φ₂ ≤ φ₁ :=
  ⟨zeroMulFunctional 1, zeroMulFunctional 2, fun h ↦ by
    have h1 := DFunLike.congr_fun h (ZeroMulComplex.ofComplex 1)
    simp only [zeroMulFunctional_apply, LinearEquiv.symm_apply_apply, mul_one] at h1
    norm_num at h1, fun _ ↦ by simp, fun _ ↦ by simp⟩

section UnitalRingOnly
variable {A : Type*} [Ring A] [Module ℂ A] [StarRing A]

/-- At the identity of a unital $*$-algebra, `φ 1` is nonnegative in `ℂ`. -/
theorem apply_one_nonneg (φ : StarPositiveFunctional A) : 0 ≤ φ 1 := by
  simpa using φ.square_nonneg 1

/-- The imaginary part of `φ 1` vanishes for every positive functional `φ`. -/
@[simp, grind =] theorem apply_one_im (φ : StarPositiveFunctional A) : (φ 1).im = 0 :=
  (φ.apply_one_nonneg).2.symm

/-- The real part of `φ 1` is nonnegative for every positive functional `φ`. -/
theorem apply_one_re_nonneg (φ : StarPositiveFunctional A) : 0 ≤ (φ 1).re := (φ.apply_one_nonneg).1

/-- A nonzero positive functional `φ` is **pure** if every `ψ ≤ φ` satisfies `ψ = c • φ`
(`c ≤ 1`). -/
def IsPure (φ : StarPositiveFunctional A) : Prop :=
  φ ≠ 0 ∧ ∀ ψ : StarPositiveFunctional A, ψ ≤ φ → ∃ c : ℝ≥0, c ≤ 1 ∧ ψ = c • φ

/-- Definitional equality unfolding `φ.IsPure`. -/
theorem isPure_def (φ : StarPositiveFunctional A) :
    φ.IsPure = (φ ≠ 0 ∧ ∀ ψ : StarPositiveFunctional A, ψ ≤ φ → ∃ c : ℝ≥0, c ≤ 1 ∧ ψ = c • φ) := rfl

/-- Characterization of purity `φ.IsPure` in terms of dominated positive functionals. -/
@[simp, grind =] theorem isPure_iff {φ : StarPositiveFunctional A} :
    φ.IsPure ↔
      φ ≠ 0 ∧ ∀ ψ : StarPositiveFunctional A, ψ ≤ φ → ∃ c : ℝ≥0, c ≤ 1 ∧ ψ = c • φ := Iff.rfl
end UnitalRingOnly

section UnitalPolarization
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Compression by the multiplicative identity `1` leaves `φ` unchanged. -/
@[simp, grind =] theorem conj_one (φ : StarPositiveFunctional A) : φ.conj (1 : A) = φ := by
  ext a; simp

/-- **Unital four-square polarization identity**:
$4 a = \sum_{k=0}^3 (-i)^k (1 + i^k a)^* (1 + i^k a)$. -/
theorem four_smul_eq_sum_star_mul_self (a : A) :
    4 • a = ∑ k : Fin 4, (-Complex.I) ^ (k : ℕ) •
        (star (1 + Complex.I ^ (k : ℕ) • a) * (1 + Complex.I ^ (k : ℕ) • a)) := by
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hmI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hmI3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, hmI2]; ring
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, pow_zero, pow_one, Complex.I_sq, hI3,
    hmI2, hmI3, one_smul, neg_smul, star_add, star_one, star_smul, star_neg, Complex.star_def,
    Complex.conj_I, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, smul_mul_assoc,
    TauCeti.mul_smul_comm_of_starModule, smul_add, smul_neg, smul_smul, Complex.I_mul_I]
  rw [← Nat.cast_smul_eq_nsmul ℂ 4 a]; module

/-- Two $\mathbb{C}$-linear maps out of a unital complex $*$-algebra agreeing on squares
are equal. -/
theorem ext_star_mul_self {E : Type*} [AddCommGroup E] [Module ℂ E] {f g : A →ₗ[ℂ] E}
    (h : ∀ x : A, f (star x * x) = g (star x * x)) : f = g := by
  ext a; refine smul_right_injective E (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num) ?_
  calc ((4 : ℕ) : ℂ) • f a = f (4 • a) := by rw [← f.map_smul, Nat.cast_smul_eq_nsmul ℂ 4 a]
    _ = g (4 • a) := by
        rw [four_smul_eq_sum_star_mul_self a, map_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, h]
    _ = ((4 : ℕ) : ℂ) • g a := by rw [← Nat.cast_smul_eq_nsmul ℂ 4 a, g.map_smul]

/-- Square domination on a unital complex $*$-algebra upgrades `instPreorder` to `PartialOrder`. -/
instance instPartialOrder : PartialOrder (StarPositiveFunctional A) :=
  { instPreorder with
    le_antisymm := fun _ _ h₁ h₂ ↦ ext fun a ↦ LinearMap.congr_fun
      (ext_star_mul_self fun x ↦ le_antisymm (h₁ x) (h₂ x)) a }

/-- **Unital Cauchy–Schwarz inequality**: `‖φ a‖ ^ 2 ≤ (φ 1).re * (φ (star a * a)).re`. -/
theorem norm_apply_sq_le (φ : StarPositiveFunctional A) (a : A) :
    ‖φ a‖ ^ 2 ≤ (φ 1).re * (φ (star a * a)).re := by
  have hSMul : SMulCommClass ℂ A A := ⟨fun c x y ↦ (TauCeti.mul_smul_comm_of_starModule c x y).symm⟩
  have hcs := φ.toLinearMap.norm_map_star_mul_sq_le φ.square_nonneg 1 a
  simp only [toLinearMap_apply, star_one, one_mul, mul_one] at hcs
  have h1 : ‖φ 1‖ = (φ 1).re := (Complex.re_eq_norm.mpr φ.apply_one_nonneg).symm
  have ha : ‖φ (star a * a)‖ = (φ (star a * a)).re :=
    (Complex.re_eq_norm.mpr (φ.square_nonneg a)).symm
  rwa [h1, ha] at hcs

/-- A positive functional on a unital complex $*$-algebra vanishes at `1` iff it is zero. -/
@[simp, grind =] theorem apply_one_eq_zero_iff (φ : StarPositiveFunctional A) : φ 1 = 0 ↔ φ = 0 :=
  ⟨fun h1 ↦ ext fun a ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
    (by have h := φ.norm_apply_sq_le a; rwa [h1, Complex.zero_re, zero_mul] at h) (sq_nonneg _),
   fun h0 ↦ by simp [h0]⟩
end UnitalPolarization

section AdmissibleNonUnital
variable {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A]

/-- `φ` is **Hilbert-admissible** if `φ.leftMul a` is continuous on `φ.GNS` for every `a : A`. -/
def IsAdmissible (φ : StarPositiveFunctional A) : Prop := ∀ a : A, Continuous (φ.leftMul a)

/-- Definitional equality unfolding `φ.IsAdmissible`. -/
theorem isAdmissible_def (φ : StarPositiveFunctional A) :
    φ.IsAdmissible = ∀ a : A, Continuous (φ.leftMul a) := rfl

/-- `φ.IsAdmissible` holds iff `φ.leftMul a` is continuous for every `a : A`. -/
@[simp, grind =] theorem isAdmissible_iff {φ : StarPositiveFunctional A} :
    φ.IsAdmissible ↔ ∀ a : A, Continuous (φ.leftMul a) := Iff.rfl

/-- Quadratic-bound characterization of Hilbert admissibility `φ.IsAdmissible`. -/
theorem isAdmissible_iff_forall_exists_bound {φ : StarPositiveFunctional A} :
    φ.IsAdmissible ↔ ∀ a : A, ∃ R : ℝ, 0 ≤ R ∧
      ∀ b : A, φ (star b * star a * a * b) ≤ (R : ℂ) ^ 2 * φ (star b * b) :=
  forall_congr' φ.continuous_leftMul_iff

/-- The zero positive functional is Hilbert-admissible. -/
theorem IsAdmissible.zero : (0 : StarPositiveFunctional A).IsAdmissible :=
  isAdmissible_iff_forall_exists_bound.mpr fun _ ↦ ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Hilbert-admissible positive functionals are closed under addition. -/
theorem IsAdmissible.add {φ ψ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (hψ : ψ.IsAdmissible) : (φ + ψ).IsAdmissible := by
  rw [isAdmissible_iff_forall_exists_bound] at hφ hψ ⊢
  intro a; obtain ⟨R₁, hR₁, hb₁⟩ := hφ a; obtain ⟨R₂, hR₂, hb₂⟩ := hψ a
  refine ⟨max R₁ R₂, le_max_of_le_left hR₁, fun b ↦ ?_⟩
  have hsq {r : ℝ} (hr : 0 ≤ r) (hrm : r ≤ max R₁ R₂) :
      (r : ℂ) ^ 2 ≤ ((max R₁ R₂ : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.real_le_real]
    exact pow_le_pow_left₀ hr hrm 2
  simp only [add_apply, mul_add]
  exact add_le_add
    ((hb₁ b).trans (mul_le_mul_of_nonneg_right (hsq hR₁ (le_max_left R₁ R₂)) (φ.square_nonneg b)))
    ((hb₂ b).trans (mul_le_mul_of_nonneg_right (hsq hR₂ (le_max_right R₁ R₂)) (ψ.square_nonneg b)))

/-- Hilbert-admissible positive functionals are closed under `ℝ≥0`-scaling. -/
theorem IsAdmissible.nnreal_smul {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (c : ℝ≥0) : (c • φ).IsAdmissible := by
  rw [isAdmissible_iff_forall_exists_bound] at hφ ⊢
  intro a; obtain ⟨R, hR, hb⟩ := hφ a; refine ⟨R, hR, fun b ↦ ?_⟩
  simp only [nnreal_smul_apply, NNReal.smul_def, Complex.real_smul]
  rw [mul_left_comm ((R : ℂ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (hb b) (Complex.zero_le_real.mpr c.val_nonneg)

/-- Pulling back along a non-unital $*$-homomorphism preserves Hilbert admissibility. -/
theorem IsAdmissible.comp {B : Type*} [NonUnitalRing B] [Module ℂ B] [StarRing B]
    [StarModule ℂ B] [IsScalarTower ℂ B B] {φ : StarPositiveFunctional B} (hφ : φ.IsAdmissible)
    {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) :
    (φ.comp f).IsAdmissible := by
  rw [isAdmissible_iff_forall_exists_bound] at hφ ⊢
  intro a; obtain ⟨R, hR, hb⟩ := hφ (f a)
  exact ⟨R, hR, fun b ↦ by simpa only [comp_apply, map_mul, StarHomClass.map_star] using hb (f b)⟩

/-- Interior compression `φ.conj x` preserves Hilbert admissibility. -/
theorem IsAdmissible.conj {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible) (x : A) :
    (φ.conj x).IsAdmissible :=
  isAdmissible_iff_forall_exists_bound.mpr fun a ↦
    ⟨‖φ.hilbertLeftMul (hφ a)‖, norm_nonneg (φ.hilbertLeftMul (hφ a)), fun b ↦ by
      simpa only [conj_apply, star_mul, mul_assoc] using
        (φ.norm_hilbertLeftMul_le_iff (hφ a)
          (norm_nonneg (φ.hilbertLeftMul (hφ a)))).mp le_rfl (b * x)⟩

/-- Compression contracts GNS operator norms. -/
theorem norm_hilbertLeftMul_conj_le {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (x a : A) : ‖(φ.conj x).hilbertLeftMul (hφ.conj x a)‖ ≤ ‖φ.hilbertLeftMul (hφ a)‖ := by
  rw [(φ.conj x).norm_hilbertLeftMul_le_iff (hφ.conj x a) (norm_nonneg (φ.hilbertLeftMul (hφ a)))]
  exact fun b ↦ by simpa only [conj_apply, star_mul, mul_assoc] using
    (φ.norm_hilbertLeftMul_le_iff (hφ a) (norm_nonneg (φ.hilbertLeftMul (hφ a)))).mp le_rfl (b * x)
end AdmissibleNonUnital

section AdmissibleUnital
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- An **admissible quasi-state** is an admissible positive functional with `(φ 1).re ≤ 1`. -/
def IsAdmissibleQuasiState (φ : StarPositiveFunctional A) : Prop := φ.IsAdmissible ∧ (φ 1).re ≤ 1

/-- Definitional equality unfolding `φ.IsAdmissibleQuasiState`. -/
theorem isAdmissibleQuasiState_def (φ : StarPositiveFunctional A) :
    φ.IsAdmissibleQuasiState = (φ.IsAdmissible ∧ (φ 1).re ≤ 1) := rfl

/-- Characterization of `φ.IsAdmissibleQuasiState`. -/
@[simp, grind =] theorem isAdmissibleQuasiState_iff {φ : StarPositiveFunctional A} :
    φ.IsAdmissibleQuasiState ↔ φ.IsAdmissible ∧ (φ 1).re ≤ 1 := Iff.rfl

/-- An **admissible state** is an admissible positive functional normalized by `φ 1 = 1`. -/
def IsAdmissibleState (φ : StarPositiveFunctional A) : Prop := φ.IsAdmissible ∧ φ 1 = 1

/-- Definitional equality unfolding `φ.IsAdmissibleState`. -/
theorem isAdmissibleState_def (φ : StarPositiveFunctional A) :
    φ.IsAdmissibleState = (φ.IsAdmissible ∧ φ 1 = 1) := rfl

/-- Characterization of `φ.IsAdmissibleState`. -/
@[simp, grind =] theorem isAdmissibleState_iff {φ : StarPositiveFunctional A} :
    φ.IsAdmissibleState ↔ φ.IsAdmissible ∧ φ 1 = 1 := Iff.rfl

/-- Every admissible state is an admissible quasi-state. -/
theorem IsAdmissibleState.isAdmissibleQuasiState {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissibleState) : φ.IsAdmissibleQuasiState := ⟨hφ.1, by rw [hφ.2, Complex.one_re]⟩

/-- The zero positive functional is an admissible quasi-state. -/
theorem IsAdmissibleQuasiState.zero : (0 : StarPositiveFunctional A).IsAdmissibleQuasiState :=
  ⟨IsAdmissible.zero, by simp⟩
end AdmissibleUnital

section UnboundedSeparation
private def geomEval (n : ℕ) : TauCeti.StarPolynomial ℂ Unit →⋆ₐ[ℂ] ℂ :=
  TauCeti.StarPolynomial.lift (fun _ ↦ (n : ℂ))

private theorem summable_geomTerm_norm (p : TauCeti.StarPolynomial ℂ Unit) :
    Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ‖geomEval n p‖) := by
  have hpoly : ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      ∀ n : ℕ, ‖geomEval n p‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ d := by
    induction p using TauCeti.StarPolynomial.induction with
    | algebraMap r =>
      exact ⟨‖r‖, 0, norm_nonneg r, fun n ↦ by rw [geomEval, AlgHomClass.commutes]; simp⟩
    | X _ => exact ⟨1, 1, zero_le_one, fun n ↦ by simp [geomEval, TauCeti.StarPolynomial.lift_X]⟩
    | star_X _ =>
      exact ⟨1, 1, zero_le_one, fun n ↦ by simp [geomEval, TauCeti.StarPolynomial.lift_star_X]⟩
    | mul p q hp hq =>
      obtain ⟨Cp, dp, hCp, hp⟩ := hp; obtain ⟨Cq, dq, hCq, hq⟩ := hq
      refine ⟨Cp * Cq, dp + dq, mul_nonneg hCp hCq, fun n ↦ ?_⟩
      simpa only [map_mul, norm_mul, pow_add, mul_mul_mul_comm] using
        mul_le_mul (hp n) (hq n) (norm_nonneg _) (by positivity)
    | add p q hp hq =>
      obtain ⟨Cp, dp, hCp, hp⟩ := hp; obtain ⟨Cq, dq, hCq, hq⟩ := hq
      refine ⟨Cp + Cq, max dp dq, add_nonneg hCp hCq, fun n ↦ ?_⟩
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [map_add]; refine (norm_add_le _ _).trans <| (add_le_add (hp n) (hq n)).trans ?_
      rw [add_mul]; exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left dp dq)) hCp)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right dp dq)) hCq)
  obtain ⟨C, d, _, hbound⟩ := hpoly
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * (2⁻¹ : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1 (f := fun k : ℕ ↦ (k : ℝ) ^ d * (2⁻¹ : ℝ) ^ k)).mpr
      (summable_pow_mul_geometric_of_norm_lt_one d (by norm_num))
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ (mul_le_mul_of_nonneg_left (hbound n) (by positivity)).trans_eq (by ring))
    (hsum.mul_left C)

private theorem geomTerm_star_mul_self (p : TauCeti.StarPolynomial ℂ Unit) (n : ℕ) :
    ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n (star p * p) =
      (((2⁻¹ : ℝ) ^ (n + 1) * ‖geomEval n p‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, StarHomClass.map_star, Complex.star_def, RCLike.conj_mul]; push_cast; rfl

/-- The geometric moment functional $\gamma(p) = \sum_{n=0}^\infty 2^{-(n+1)} \mathrm{ev}_n(p)$ on
`TauCeti.StarPolynomial ℂ Unit`. -/
def geomStarPositiveFunctional : StarPositiveFunctional (TauCeti.StarPolynomial ℂ Unit) where
  toLinearMap :=
    { toFun p := ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * TauCeti.StarPolynomial.lift (fun _ ↦ (n : ℂ)) p
      map_add' p q := by
        have hs (r : TauCeti.StarPolynomial ℂ Unit) :
            Summable (fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n r) :=
          Summable.of_norm_bounded (summable_geomTerm_norm r) fun n ↦ by
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_two]
        simp only [map_add, mul_add]; exact (hs p).tsum_add (hs q)
      map_smul' c p := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm _ c]; exact tsum_mul_left }
  square_nonneg p := by
    change 0 ≤ ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n (star p * p)
    simp only [geomTerm_star_mul_self, ← Complex.ofReal_tsum]
    exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ by positivity)

/-- Series evaluation formula for `geomStarPositiveFunctional`. -/
@[grind =] theorem geomStarPositiveFunctional_apply (p : TauCeti.StarPolynomial ℂ Unit) :
    geomStarPositiveFunctional p =
      ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * TauCeti.StarPolynomial.lift (fun _ ↦ (n : ℂ)) p := rfl

private theorem tsum_geom_half : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = 1 := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_inv_two]
  norm_num

/-- `geomStarPositiveFunctional` is normalized (`γ(1) = 1`). -/
@[simp, grind =] theorem geomStarPositiveFunctional_one : geomStarPositiveFunctional 1 = 1 := by
  have h1 (n : ℕ) : ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n 1 = (((2⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    rw [map_one, mul_one]; push_cast; rfl
  rw [geomStarPositiveFunctional_apply]
  change (∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n 1) = 1
  simp_rw [h1, ← Complex.ofReal_tsum, tsum_geom_half, Complex.ofReal_one]

/-- Despite `geomStarPositiveFunctional 1 = 1`, `geomStarPositiveFunctional` is not admissible. -/
theorem not_isAdmissible_geomStarPositiveFunctional :
    ¬ geomStarPositiveFunctional.IsAdmissible := by
  intro hadm
  let X₀ : TauCeti.StarPolynomial ℂ Unit := TauCeti.StarPolynomial.X ()
  obtain ⟨R, hR, hbound⟩ := (geomStarPositiveFunctional.continuous_leftMul_iff X₀).mp (hadm X₀)
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hnorm_pow (j n : ℕ) : ‖geomEval n (X₀ ^ j)‖ ^ 2 = ((n : ℝ) ^ 2) ^ j := by
    rw [map_pow, show geomEval n X₀ = (n : ℂ) from TauCeti.StarPolynomial.lift_X _ (), norm_pow,
      Complex.norm_natCast]; ring
  have hpow_le (m : ℕ) : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) ^ m) ≤ (M ^ 2) ^ m := by
    induction m with
    | zero => simp only [pow_zero, mul_one, tsum_geom_half, le_refl]
    | succ k ih =>
      have hb := hbound (X₀ ^ k)
      rw [show star (X₀ ^ k) * star X₀ * X₀ * X₀ ^ k = star (X₀ ^ (k + 1)) * X₀ ^ (k + 1) by
        simp [pow_succ', mul_assoc], geomStarPositiveFunctional_apply,
        geomStarPositiveFunctional_apply] at hb
      change (∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n (star (X₀ ^ (k + 1)) * X₀ ^ (k + 1))) ≤
        (R : ℂ) ^ 2 * ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ (n + 1)) * geomEval n (star (X₀ ^ k) * X₀ ^ k) at hb
      simp only [geomTerm_star_mul_self, ← Complex.ofReal_tsum, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.real_le_real, hnorm_pow] at hb
      exact hb.trans <| (mul_le_mul (pow_le_pow_left₀ hR (le_max_left R 1) 2) ih
        (tsum_nonneg fun _ ↦ by positivity) (sq_nonneg M)).trans_eq (pow_succ' (M ^ 2) k).symm
  let N : ℕ := Nat.floor (2 * M) + 1
  have hNM : 2 * M < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (2 * M)
  have hsum : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) ^ (N + 1)) :=
    (summable_geomTerm_norm (star (X₀ ^ (N + 1)) * X₀ ^ (N + 1))).congr fun n ↦ by
      rw [map_mul, StarHomClass.map_star, norm_mul, norm_star, ← sq, hnorm_pow]
  have hterm : (2⁻¹ : ℝ) ^ (N + 1) * ((N : ℝ) ^ 2) ^ (N + 1) ≤ (M ^ 2) ^ (N + 1) :=
    (hsum.le_tsum N fun _ _ ↦ by positivity).trans (hpow_le (N + 1))
  have h4M : (4 : ℝ) ^ (N + 1) * (M ^ 2) ^ (N + 1) ≤ ((N : ℝ) ^ 2) ^ (N + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) (N + 1)
  have hmul' : (4 : ℝ) ^ (N + 1) * (M ^ 2) ^ (N + 1) ≤ (2 : ℝ) ^ (N + 1) * (M ^ 2) ^ (N + 1) := by
    have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4M (by positivity)).trans hterm)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (N + 1))
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul] at this
  exact (pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < 4) (by positivity) (Nat.succ_ne_zero N)).not_ge
    (le_of_mul_le_mul_right hmul' (pow_pos (sq_pos_of_pos hM_pos) (N + 1)))
end UnboundedSeparation

section UnitaryUniquenessNonUnital
variable {A H : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm agreement between a realization `(π, ξ)` and `φ.hilbertClassMap`. -/
theorem norm_apply_eq_norm_hilbertClassMap (φ : StarPositiveFunctional A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b)) (a : A) :
    ‖π a ξ‖ = ‖φ.hilbertClassMap a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), φ.norm_hilbertClassMap_sq]
  have h2 : ⟪π a ξ, π a ξ⟫_ℂ = φ (star a * a) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← StarHomClass.map_star, ← mul_apply_eq_comp, ← map_mul, hinner a a]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (π a ξ), h2]; rfl

/-- Canonical unitary equivalence `φ.HilbertGNS ≃ₗᵢ[ℂ] H` onto a dense-orbit realization. -/
def gnsUnitaryEquiv (φ : StarPositiveFunctional A) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b)) : φ.HilbertGNS ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry φ.hilbertClassMap
    ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (LinearMap.ofClass π))
    φ.denseRange_hilbertClassMap hcyc (φ.norm_apply_eq_norm_hilbertClassMap π ξ hinner)

/-- Action of `gnsUnitaryEquiv` on the dense GNS image `φ.hilbertClassMap a`. -/
@[simp, grind =] theorem gnsUnitaryEquiv_hilbertClassMap (φ : StarPositiveFunctional A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b)) (a : A) :
    φ.gnsUnitaryEquiv π ξ hcyc hinner (φ.hilbertClassMap a) = π a ξ :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- Action of the inverse `(gnsUnitaryEquiv).symm` on orbit vectors `π a ξ`. -/
@[simp, grind =] theorem gnsUnitaryEquiv_symm_apply (φ : StarPositiveFunctional A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b)) (a : A) :
    (φ.gnsUnitaryEquiv π ξ hcyc hinner).symm (π a ξ) = φ.hilbertClassMap a :=
  (φ.gnsUnitaryEquiv π ξ hcyc hinner).injective (by simp)

/-- `gnsUnitaryEquiv` intertwines `φ.hilbertLeftMul` with `π a`. -/
@[simp] theorem gnsUnitaryEquiv_intertwines (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b)) (a : A) (v : φ.HilbertGNS) :
    φ.gnsUnitaryEquiv π ξ hcyc hinner (φ.hilbertLeftMul (hφ a) v) =
      π a (φ.gnsUnitaryEquiv π ξ hcyc hinner v) :=
  φ.denseRange_hilbertClassMap.induction_on v (isClosed_eq (by fun_prop) (by fun_prop))
    fun _ ↦ by simp [map_mul]

/-- Uniqueness of the GNS unitary equivalence on dense-orbit realizations. -/
theorem gnsUnitaryEquiv_unique (φ : StarPositiveFunctional A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a b : A, ⟪ξ, π (star a * b) ξ⟫_ℂ = φ (star a * b))
    {U : φ.HilbertGNS ≃ₗᵢ[ℂ] H} (hU : ∀ a : A, U (φ.hilbertClassMap a) = π a ξ) :
    U = φ.gnsUnitaryEquiv π ξ hcyc hinner := by
  ext v; exact congrFun (φ.denseRange_hilbertClassMap.equalizer U.continuous
    (φ.gnsUnitaryEquiv π ξ hcyc hinner).continuous (funext fun a ↦ by simp [hU a])) v
end UnitaryUniquenessNonUnital

section UnitaryUniquenessUnital
variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unitary uniqueness of cyclic bounded GNS realizations (unital form).** -/
theorem existsUnique_gnsUnitaryEquiv (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hinner : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a) :
    ∃! U : φ.HilbertGNS ≃ₗᵢ[ℂ] H, U φ.hilbertCyclicVector = ξ ∧
      ∀ (a : A) (v : φ.HilbertGNS), U (φ.boundedRepresentation hφ a v) = π a (U v) := by
  have hinner₂ : ∀ a b : A, ⟪ξ, π.toNonUnitalStarAlgHom (star a * b) ξ⟫_ℂ = φ (star a * b) :=
    fun a b ↦ hinner (star a * b)
  refine ⟨φ.gnsUnitaryEquiv π.toNonUnitalStarAlgHom ξ hcyc hinner₂, ⟨?_, fun a v ↦ ?_⟩, ?_⟩
  · rw [φ.hilbertCyclicVector_def]
    simpa using φ.gnsUnitaryEquiv_hilbertClassMap π.toNonUnitalStarAlgHom ξ hcyc hinner₂ 1
  · rw [φ.boundedRepresentation_apply (hA := hφ)]
    exact φ.gnsUnitaryEquiv_intertwines hφ π.toNonUnitalStarAlgHom ξ hcyc hinner₂ a v
  · rintro U ⟨hvec, hinter⟩
    refine φ.gnsUnitaryEquiv_unique π.toNonUnitalStarAlgHom ξ hcyc hinner₂ fun a ↦ ?_
    rw [← φ.boundedRepresentation_hilbertCyclicVector hφ a, hinter a φ.hilbertCyclicVector, hvec]
    rfl
end UnitaryUniquenessUnital

end TauCeti.StarPositiveFunctional
