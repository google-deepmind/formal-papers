module

public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

/-!
# Characteristic-Free Pfaffians: Divided-Power Functionals and Matrix Forms

For a commutative ring `R`, an `R`-module `M`, and a natural number `m`, every alternating
`R`-bilinear form `ω : LinearMap.BilinForm R M` (`LinearMap.IsAlt ω`, i.e. `∀ x, ω x x = 0`)
determines an alternating `2`-form `hω.toAlternatingMap : M [⋀^Fin 2]→ₗ[R] R` whose `m`-th divided
exterior power `AlternatingMap.dividedPow hω.toAlternatingMap m : M [⋀^Fin (2 * m)]→ₗ[R] R` is
defined over arbitrary commutative rings without dividing by `2` or `m!`. Descending along the
universal alternating map `exteriorPower.ιMulti R (2 * m)` yields a canonical linear functional
`exteriorPower.dividedPowDual hω : Module.Dual R (⋀[R]^(2 * m) M)`, and evaluating this functional
on the top exterior generator of an ordered basis `b : Module.Basis (Fin (2 * m)) R M` defines the
characteristic-free Pfaffian `LinearMap.IsAlt.pfaffian hω b : R`.

In matrix coordinates, every `2m × 2m` matrix `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R` has an
associated strictly upper-triangular alternating bilinear form `Matrix.upperAltBilinForm A` on
`Fin (2 * m) → R` (which coincides with `Matrix.toBilin' A` whenever `A` is alternating:
`Aᵀ = -A` and `∀ i, A i i = 0`), and `Matrix.pfaffian A` is defined as the Pfaffian of
`Matrix.upperAltBilinForm A` in the standard basis `Pi.basisFun R (Fin (2 * m))`.

## Main declarations

* `LinearMap.IsAlt.comp`: pullback preservation of `LinearMap.IsAlt` along a linear map.
* `exteriorPower.dividedPowDual`, `exteriorPower.dividedPowDual_def`,
  `exteriorPower.dividedPowDual_ιMulti`, `exteriorPower.dividedPowDual_comp`: canonical
  top-exterior linear functional induced by the `m`-th divided exterior power of an alternating
  bilinear form and its pullback naturality.
* `LinearMap.IsAlt.pfaffian`, `LinearMap.IsAlt.pfaffian_def`,
  `LinearMap.IsAlt.pfaffian_eq_dividedPow_apply`, `LinearMap.IsAlt.pfaffian_congr`,
  `LinearMap.IsAlt.dividedPow_apply_eq_pfaffian_mul_det`, `LinearMap.IsAlt.pfaffian_comp`,
  `LinearMap.IsAlt.pfaffian_change_basis`: characteristic-free Pfaffian of an alternating bilinear
  form with respect to a `Fin (2 * m)` basis, top-exterior determinant factorization, endomorphism
  pullback equivariance, and change-of-basis law.
* `Matrix.upperAltBilinForm`, `Matrix.upperAltBilinForm_def`, `Matrix.upperAltBilinForm_apply`,
  `Matrix.isAlt_upperAltBilinForm`, `Matrix.upperAltBilinForm_single_single`,
  `Matrix.upperAltBilinForm_zero`, `Matrix.upperAltBilinForm_smul`,
  `Matrix.upperAltBilinForm_eq_toBilin'_of_isAlt`, `Matrix.isAlt_toBilin'_of_isAlt`: strictly
  upper-triangular alternating bilinear form of a square matrix and agreement with
  `Matrix.toBilin'` on alternating matrices.
* `Matrix.pfaffian`, `Matrix.pfaffian_def`, `Matrix.pfaffian_eq_dividedPow_apply`,
  `Matrix.pfaffian_eq_of_isAlt`: characteristic-free matrix Pfaffian and agreement with the
  Pfaffian of `Matrix.toBilin' A` on alternating matrices.
-/

@[expose] public section

/-! ### 1. Top-Exterior Divided-Power Functionals and Pfaffians of Alternating Forms -/

namespace LinearMap.IsAlt

/-- Pulling back an alternating bilinear map `ω` along an `R`-linear map `f : N →ₗ[R] M` in both
arguments preserves `LinearMap.IsAlt`. -/
protected theorem comp {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {ω : M →ₗ[R] M →ₗ[R] P} (hω : LinearMap.IsAlt ω) (f : N →ₗ[R] M) :
    LinearMap.IsAlt (ω.compl₁₂ f f) :=
  fun x ↦ hω (f x)

end LinearMap.IsAlt

namespace exteriorPower

section DividedPowDual

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Given an alternating `R`-bilinear form `ω : LinearMap.BilinForm R M` (`hω : LinearMap.IsAlt ω`)
and `m : ℕ`, `exteriorPower.dividedPowDual hω : Module.Dual R (⋀[R]^(2 * m) M)` is the canonical
`R`-linear functional on the `(2 * m)`-th exterior power induced via
`exteriorPower.alternatingMapLinearEquiv` by the `m`-th divided exterior power
`AlternatingMap.dividedPow hω.toAlternatingMap m`. -/
noncomputable def dividedPowDual {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω) :
    Module.Dual R (⋀[R]^(2 * m) M) :=
  alternatingMapLinearEquiv (AlternatingMap.dividedPow hω.toAlternatingMap m)

/-- Definitional unfolding of `exteriorPower.dividedPowDual` via
`exteriorPower.alternatingMapLinearEquiv` and `AlternatingMap.dividedPow`. -/
theorem dividedPowDual_def {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω) :
    dividedPowDual (m := m) hω =
      alternatingMapLinearEquiv (AlternatingMap.dividedPow hω.toAlternatingMap m) :=
  rfl

/-- Evaluating `exteriorPower.dividedPowDual hω` on a pure `(2 * m)`-fold wedge
`exteriorPower.ιMulti R (2 * m) v` recovers `AlternatingMap.dividedPow hω.toAlternatingMap m v`. -/
@[simp, grind =]
theorem dividedPowDual_ιMulti {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (v : Fin (2 * m) → M) :
    dividedPowDual hω (ιMulti R (2 * m) v) = AlternatingMap.dividedPow hω.toAlternatingMap m v :=
  alternatingMapLinearEquiv_apply_ιMulti (AlternatingMap.dividedPow hω.toAlternatingMap m) v

/-- Naturality of `exteriorPower.dividedPowDual` under pullback of alternating bilinear forms along
an `R`-linear map `g : N →ₗ[R] M`. -/
theorem dividedPowDual_comp {N : Type*} [AddCommGroup N] [Module R N] {m : ℕ}
    {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω) (g : N →ₗ[R] M) :
    dividedPowDual (m := m) (hω.comp g) =
      (dividedPowDual (m := m) hω).comp (map (2 * m) g) := by
  ext v
  have hcomp : (hω.comp g).toAlternatingMap = hω.toAlternatingMap.compLinearMap g := by
    ext u
    simp [LinearMap.IsAlt.toAlternatingMap_apply]
  simp only [LinearMap.compAlternatingMap_apply, dividedPowDual_ιMulti, LinearMap.comp_apply,
    map_apply_ιMulti, hcomp, ← AlternatingMap.dividedPow_compLinearMap,
    AlternatingMap.compLinearMap_apply]
  rfl

end DividedPowDual

end exteriorPower

namespace LinearMap.IsAlt

section FormPfaffian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **characteristic-free Pfaffian** `hω.pfaffian b : R` of an alternating `R`-bilinear form
`ω : LinearMap.BilinForm R M` (`hω : LinearMap.IsAlt ω`) with respect to an ordered basis
`b : Module.Basis (Fin (2 * m)) R M`, defined by evaluating `exteriorPower.dividedPowDual hω` on
the top exterior generator `exteriorPower.ιMulti R (2 * m) ⇑b`. -/
noncomputable def pfaffian {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (b : Module.Basis (Fin (2 * m)) R M) : R :=
  exteriorPower.dividedPowDual hω (exteriorPower.ιMulti R (2 * m) ⇑b)

/-- Definitional unfolding of `LinearMap.IsAlt.pfaffian` via `exteriorPower.dividedPowDual` and
`exteriorPower.ιMulti`. -/
theorem pfaffian_def {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (b : Module.Basis (Fin (2 * m)) R M) :
    hω.pfaffian b = exteriorPower.dividedPowDual hω (exteriorPower.ιMulti R (2 * m) ⇑b) :=
  rfl

/-- Evaluating `hω.pfaffian b` coincides with evaluating the `m`-th divided exterior power
`AlternatingMap.dividedPow hω.toAlternatingMap m` directly on the ordered basis tuple `⇑b`. -/
theorem pfaffian_eq_dividedPow_apply {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (b : Module.Basis (Fin (2 * m)) R M) :
    hω.pfaffian b = AlternatingMap.dividedPow hω.toAlternatingMap m ⇑b := by
  rw [pfaffian_def, exteriorPower.dividedPowDual_ιMulti]

/-- Proof-irrelevance congruence for `LinearMap.IsAlt.pfaffian` when two alternating bilinear forms
are equal. -/
theorem pfaffian_congr {m : ℕ} {ω₁ ω₂ : LinearMap.BilinForm R M}
    (h₁ : LinearMap.IsAlt ω₁) (h₂ : LinearMap.IsAlt ω₂)
    (h : ω₁ = ω₂) (b : Module.Basis (Fin (2 * m)) R M) :
    h₁.pfaffian b = h₂.pfaffian b := by
  subst h
  rfl

/-- **Top-exterior determinant factorization of divided powers.** For any basis
`b : Module.Basis (Fin (2 * m)) R M` and tuple `v : Fin (2 * m) → M`, the `m`-th divided exterior
power of `hω.toAlternatingMap` evaluates on `v` as `hω.pfaffian b * b.det v`. -/
theorem dividedPow_apply_eq_pfaffian_mul_det {m : ℕ} {ω : LinearMap.BilinForm R M}
    (hω : LinearMap.IsAlt ω) (b : Module.Basis (Fin (2 * m)) R M) (v : Fin (2 * m) → M) :
    AlternatingMap.dividedPow hω.toAlternatingMap m v = hω.pfaffian b * b.det v := by
  rw [← exteriorPower.dividedPowDual_ιMulti, b.exteriorPower_ιMulti_eq_det_smul v, map_smul,
    ← pfaffian_def, smul_eq_mul, mul_comm]

/-- **Endomorphism pullback equivariance of the Pfaffian.** Pulling back an alternating bilinear
form `ω` along an endomorphism `f : M →ₗ[R] M` multiplies its Pfaffian in any basis
`b : Module.Basis (Fin (2 * m)) R M` by `LinearMap.det f`. -/
theorem pfaffian_comp {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (b : Module.Basis (Fin (2 * m)) R M) (f : M →ₗ[R] M) :
    (hω.comp f).pfaffian b = LinearMap.det f * hω.pfaffian b := by
  rw [pfaffian_def, exteriorPower.dividedPowDual_comp, LinearMap.comp_apply,
    b.map_exteriorPower_top_eq_det_smul f, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    smul_eq_mul, ← pfaffian_def]

/-- Change-of-basis transformation law for `LinearMap.IsAlt.pfaffian`: changing from basis `b` to
basis `c` multiplies the Pfaffian by `b.det c`. -/
theorem pfaffian_change_basis {m : ℕ} {ω : LinearMap.BilinForm R M} (hω : LinearMap.IsAlt ω)
    (b c : Module.Basis (Fin (2 * m)) R M) :
    hω.pfaffian c = b.det c * hω.pfaffian b := by
  rw [hω.pfaffian_eq_dividedPow_apply c, hω.dividedPow_apply_eq_pfaffian_mul_det b ⇑c, mul_comm]

end FormPfaffian

end LinearMap.IsAlt

/-! ### 2. Strictly Upper-Triangular Alternating Bilinear Forms and Matrix Pfaffians -/

namespace Matrix

section UpperAltBilinForm

variable {R : Type*} [CommRing R]

/-- For any `n × n` matrix `A : Matrix (Fin n) (Fin n) R`, `A.upperAltBilinForm` is the alternating
`R`-bilinear form on `Fin n → R` associated to the strictly upper-triangular entries of `A`,
mapping `(x, y)` to
`∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * (x i * y j - x j * y i) else 0`.
-/
def upperAltBilinForm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.BilinForm R (Fin n → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * (x i * y j - x j * y i) else 0)
    (fun x₁ x₂ y ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun x y₁ y₂ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)

/-- Explicit `LinearMap.mk₂` characterization of `Matrix.upperAltBilinForm`. -/
theorem upperAltBilinForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.upperAltBilinForm =
      LinearMap.mk₂ R
        (fun x y ↦ ∑ i : Fin n, ∑ j : Fin n,
          if i < j then A i j * (x i * y j - x j * y i) else 0)
        (fun x₁ x₂ y ↦ by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring)
        (fun c x y ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring)
        (fun x y₁ y₂ ↦ by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring)
        (fun c x y ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring) :=
  rfl

/-- Pointwise sum evaluation of `Matrix.upperAltBilinForm` on `(x, y)`. -/
theorem upperAltBilinForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    A.upperAltBilinForm x y =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * (x i * y j - x j * y i) else 0 :=
  rfl

/-- For every square matrix `A`, `A.upperAltBilinForm` is an alternating bilinear form
(`LinearMap.IsAlt`). -/
theorem isAlt_upperAltBilinForm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.IsAlt A.upperAltBilinForm := by
  intro x
  rw [upperAltBilinForm_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs <;> ring

private theorem upperAltBilinForm_eq_toBilin'_ofStrictUpper {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.upperAltBilinForm = Matrix.toBilin' (Matrix.ofStrictUpper fun p ↦ A p.val.1 p.val.2) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  rw [upperAltBilinForm_apply, Matrix.toBilin'_apply]
  have hsplit (i j : Fin n) :
      x i * Matrix.ofStrictUpper (fun p ↦ A p.val.1 p.val.2) i j * y j =
        (if i < j then A i j * (x i * y j) else 0) -
          (if j < i then A j i * (x i * y j) else 0) := by
    rw [Matrix.ofStrictUpper_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceDIte, hij.not_gt, ↓reduceIte, sub_zero]; ring
    · simp
    · simp only [hji.not_gt, ↓reduceDIte, hji, ↓reduceIte, zero_sub]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then A j i * (x i * y j) else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Evaluation of `Matrix.upperAltBilinForm A` on standard basis vectors `Pi.single i 1` and
`Pi.single j 1`, returning `A i j` for `i < j`, `-A j i` for `j < i`, and `0` for `i = j`. -/
@[simp, grind =]
theorem upperAltBilinForm_single_single {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.upperAltBilinForm (Pi.single i 1) (Pi.single j 1) =
      if i < j then A i j else if j < i then -A j i else 0 := by
  rw [upperAltBilinForm_eq_toBilin'_ofStrictUpper, Matrix.toBilin'_single,
    Matrix.ofStrictUpper_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji, hji.not_gt]

/-- The strictly upper-triangular alternating bilinear form of the `n × n` zero matrix vanishes. -/
@[simp]
theorem upperAltBilinForm_zero (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).upperAltBilinForm = 0 := by
  apply LinearMap.BilinForm.toMatrix'.injective
  ext i j
  simp

/-- Scalar homogeneity of `Matrix.upperAltBilinForm`: scaling a matrix by `c : R` scales its
associated strictly upper-triangular alternating bilinear form by `c`. -/
@[simp]
theorem upperAltBilinForm_smul {n : ℕ} (c : R) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).upperAltBilinForm = c • A.upperAltBilinForm := by
  apply LinearMap.BilinForm.toMatrix'.injective
  ext i j
  simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.smul_apply, smul_eq_mul,
    upperAltBilinForm_single_single, Matrix.smul_apply]
  split_ifs <;> ring

/-- When `A` is alternating (`Aᵀ = -A` and `∀ i, A i i = 0`), `A.upperAltBilinForm` agrees with the
standard matrix bilinear form `Matrix.toBilin' A`. -/
theorem upperAltBilinForm_eq_toBilin'_of_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.upperAltBilinForm = Matrix.toBilin' A := by
  rw [upperAltBilinForm_eq_toBilin'_ofStrictUpper]
  congr 1
  refine ext_of_lt_of_transpose_eq_neg (transpose_ofStrictUpper _) hA
    (ofStrictUpper_apply_diag _) hd fun i j hij ↦ ?_
  exact ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

/-- When `A` is alternating (`Aᵀ = -A` and `∀ i, A i i = 0`), `Matrix.toBilin' A` is an
alternating bilinear form (`LinearMap.IsAlt`). -/
theorem isAlt_toBilin'_of_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    LinearMap.IsAlt (Matrix.toBilin' A) :=
  upperAltBilinForm_eq_toBilin'_of_isAlt hA hd ▸ A.isAlt_upperAltBilinForm

end UpperAltBilinForm

section MatrixPfaffian

variable {R : Type*} [CommRing R]

/-- The **characteristic-free Pfaffian** `A.pfaffian : R` of a `2m × 2m` matrix
`A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`, defined as the Pfaffian of `A.upperAltBilinForm` with
respect to the standard basis `Pi.basisFun R (Fin (2 * m))`. -/
noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  A.isAlt_upperAltBilinForm.pfaffian (Pi.basisFun R (Fin (2 * m)))

/-- Definitional unfolding of `Matrix.pfaffian` via `Matrix.upperAltBilinForm` and
`LinearMap.IsAlt.pfaffian`. -/
theorem pfaffian_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    A.pfaffian = A.isAlt_upperAltBilinForm.pfaffian (Pi.basisFun R (Fin (2 * m))) :=
  rfl

/-- Expressing `A.pfaffian` as the evaluation of `AlternatingMap.dividedPow` on the standard basis
`Pi.basisFun R (Fin (2 * m))`. -/
theorem pfaffian_eq_dividedPow_apply {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    A.pfaffian = AlternatingMap.dividedPow A.isAlt_upperAltBilinForm.toAlternatingMap m
      ⇑(Pi.basisFun R (Fin (2 * m))) :=
  A.isAlt_upperAltBilinForm.pfaffian_eq_dividedPow_apply (Pi.basisFun R (Fin (2 * m)))

/-- For an alternating matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`), `A.pfaffian` equals the
Pfaffian of `(Matrix.toBilin' A)` with respect to `Pi.basisFun R (Fin (2 * m))`. -/
theorem pfaffian_eq_of_isAlt {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.pfaffian =
      (isAlt_toBilin'_of_isAlt hA hd).pfaffian (Pi.basisFun R (Fin (2 * m))) :=
  LinearMap.IsAlt.pfaffian_congr A.isAlt_upperAltBilinForm (isAlt_toBilin'_of_isAlt hA hd)
    (upperAltBilinForm_eq_toBilin'_of_isAlt hA hd) (Pi.basisFun R (Fin (2 * m)))

end MatrixPfaffian

end Matrix
