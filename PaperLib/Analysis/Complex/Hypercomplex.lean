module

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.RealClosure.Complexification
public import TauCeti.FieldTheory.RealClosure.Sqrt

import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Hypercomplex Numbers $\mathbb{C}^*$

This module develops the hypercomplex field $\mathbb{C}^*$, defined as the quadratic
complexification `QuadraticAlgebra ℝ* (-1) 0` of `ℝ* = Hyperreal` (`ℝ*[i]` with `i ^ 2 = -1`)
and proved canonically ring-isomorphic to `Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ`.

## Main declarations

* `Hypercomplex` (notation `ℂ*`): field, `StarRing`, `Algebra ℝ* ℂ*`, `CharZero`, `IsAlgClosed`.
* Coordinates & embeddings: `mk`, `re`, `im`, `I`, `ofHyperreal`, `ofComplex`, `ofComplexHom`,
  `equivProd`, `linearEquivProd`.
* Norm-squared, modulus & square root: `normSq`, `abs`, `abs_add_le`, `abs_mul`, `sqrt`,
  `sqrt_ofComplex`.
* Sequential ultrapower & transfer: `ofSeq`, `ofSeqRingHom`, `ofSeq_eq_ofSeq`, `ofSeq_ne_ofSeq`,
  `equivGerm`.
* Nonstandard classes & standard part: `IsInfinitesimal`, `IsFinite`, `IsInfinite`,
  `InfinitelyClose`, `SameGalaxy`, `stdPart`, `finiteSubring`, `infinitesimalIdeal`,
  `finiteSubringQuotientEquiv`.
* Algebraic closedness, root stabilization & witnesses: `exists_root_of_natDegree_pos`,
  `mem_range_ofComplex_of_eval₂_eq_zero`, `isInfinite_eval₂_of_isInfinite`, `stdPartPoly`,
  `isFinite_of_isRoot_of_isFinite`, `not_surjective_ofComplex`,
  `exists_infinite_root_sq_sub_omega`, `exists_nonzero_infinitesimal_root_sq_add_epsilon`.

## References

* Melvyn B. Nathanson, *A nonstandard proof of continuity of affine varieties*, arXiv:2207.06334
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped ComplexConjugate Hyperreal Topology

noncomputable section

/-- The hypercomplex numbers `ℂ*`, constructed as the quadratic complexification `ℝ*[i]` of the
hyperreal field `ℝ*` with `i ^ 2 = -1`. -/
def Hypercomplex : Type := QuadraticAlgebra ℝ* (-1) 0

namespace Hypercomplex

@[inherit_doc] scoped notation "ℂ*" => Hypercomplex

/-! ### Canonical Instances and Coordinate API -/

/-- Canonical `Inhabited` instance on `ℂ*`, inherited from `QuadraticAlgebra ℝ* (-1) 0`. -/
instance : Inhabited ℂ* := inferInstanceAs (Inhabited (QuadraticAlgebra ℝ* (-1) 0))
/-- Canonical `Field` instance on `ℂ*`, inherited from `QuadraticAlgebra ℝ* (-1) 0`. -/
instance : Field ℂ* := inferInstanceAs (Field (QuadraticAlgebra ℝ* (-1) 0))
/-- Conjugation `StarRing` instance on `ℂ*`, inherited from `QuadraticAlgebra ℝ* (-1) 0`. -/
instance : StarRing ℂ* := inferInstanceAs (StarRing (QuadraticAlgebra ℝ* (-1) 0))
/-- Canonical `ℝ*`-algebra structure on `ℂ*`, inherited from `QuadraticAlgebra ℝ* (-1) 0`. -/
instance : Algebra ℝ* ℂ* := inferInstanceAs (Algebra ℝ* (QuadraticAlgebra ℝ* (-1) 0))
/-- `ℂ*` has characteristic zero, inherited from `QuadraticAlgebra ℝ* (-1) 0`. -/
instance : CharZero ℂ* := inferInstanceAs (CharZero (QuadraticAlgebra ℝ* (-1) 0))

open scoped TauCeti.RealClosure in
/-- `ℂ*` is algebraically closed, inherited from the real closed field `ℝ*`. -/
instance : IsAlgClosed ℂ* := inferInstanceAs (IsAlgClosed (QuadraticAlgebra ℝ* (-1) 0))

/-- Construct a hypercomplex number from its hyperreal real and imaginary parts. -/
def mk (x y : ℝ*) : ℂ* := ⟨x, y⟩

/-- The hyperreal real part of a hypercomplex number. -/
def re (z : ℂ*) : ℝ* := QuadraticAlgebra.re z

/-- The hyperreal imaginary part of a hypercomplex number. -/
def im (z : ℂ*) : ℝ* := QuadraticAlgebra.im z

@[simp, grind =] theorem re_mk (x y : ℝ*) : (mk x y).re = x := rfl
@[simp, grind =] theorem im_mk (x y : ℝ*) : (mk x y).im = y := rfl
@[simp] theorem eta (z : ℂ*) : mk z.re z.im = z := QuadraticAlgebra.mk_eta z

/-- Two hypercomplex numbers are equal if their real and imaginary parts agree. -/
@[ext]
theorem ext {z w : ℂ*} (hre : z.re = w.re) (him : z.im = w.im) : z = w :=
  QuadraticAlgebra.ext hre him

/-- The canonical equivalence between `ℂ*` and `ℝ* × ℝ*`. -/
@[simps apply symm_apply]
def equivProd : ℂ* ≃ ℝ* × ℝ* where
  toFun z := (z.re, z.im)
  invFun p := mk p.1 p.2

/-- The canonical `ℝ*`-linear equivalence between `ℂ*` and `ℝ* × ℝ*`. -/
@[simps apply symm_apply]
def linearEquivProd : ℂ* ≃ₗ[ℝ*] ℝ* × ℝ* where
  toFun z := (z.re, z.im)
  invFun p := mk p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Natural inclusion of the hyperreals `ℝ*` into the hypercomplex numbers `ℂ*`. -/
@[coe]
def ofHyperreal (x : ℝ*) : ℂ* := mk x 0

/-- Transitive coercion from `ℝ*` to `ℂ*` via `Hypercomplex.ofHyperreal`. -/
instance : CoeTC ℝ* ℂ* := ⟨ofHyperreal⟩

theorem ofHyperreal_def (x : ℝ*) : (x : ℂ*) = mk x 0 := rfl
@[simp, grind =] theorem algebraMap_apply (x : ℝ*) : algebraMap ℝ* ℂ* x = (x : ℂ*) := rfl
@[simp, norm_cast, grind =] theorem re_ofHyperreal (x : ℝ*) : (x : ℂ*).re = x := rfl
@[simp, norm_cast, grind =] theorem im_ofHyperreal (x : ℝ*) : (x : ℂ*).im = 0 := rfl

/-- The canonical inclusion `ofHyperreal : ℝ* → ℂ*` is injective. -/
theorem ofHyperreal_injective : Function.Injective ofHyperreal := fun _ _ h ↦ congrArg re h
@[simp, norm_cast] theorem ofHyperreal_inj {x y : ℝ*} : (x : ℂ*) = y ↔ x = y :=
  ofHyperreal_injective.eq_iff
/-- Coerced hyperreals `(x : ℂ*)` and `(y : ℂ*)` are distinct iff `x ≠ y` in `ℝ*`. -/
theorem ofHyperreal_ne {x y : ℝ*} : (x : ℂ*) ≠ y ↔ x ≠ y := ofHyperreal_inj.not

@[simp] theorem re_zero : (0 : ℂ*).re = 0 := rfl
@[simp] theorem im_zero : (0 : ℂ*).im = 0 := rfl
@[simp] theorem re_one : (1 : ℂ*).re = 1 := rfl
@[simp] theorem im_one : (1 : ℂ*).im = 0 := rfl
@[simp] theorem re_add (z w : ℂ*) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : ℂ*) : (z + w).im = z.im + w.im := rfl
@[simp] theorem re_neg (z : ℂ*) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : ℂ*) : (-z).im = -z.im := rfl
@[simp] theorem re_sub (z w : ℂ*) : (z - w).re = z.re - w.re := rfl
@[simp] theorem im_sub (z w : ℂ*) : (z - w).im = z.im - w.im := rfl
@[simp] theorem re_smul (r : ℝ*) (z : ℂ*) : (r • z).re = r * z.re := rfl
@[simp] theorem im_smul (r : ℝ*) (z : ℂ*) : (r • z).im = r * z.im := rfl
@[simp, norm_cast] theorem re_natCast (n : ℕ) : (n : ℂ*).re = n := rfl
@[simp, norm_cast] theorem im_natCast (n : ℕ) : (n : ℂ*).im = 0 := rfl
@[simp, norm_cast] theorem re_intCast (n : ℤ) : (n : ℂ*).re = n := rfl
@[simp, norm_cast] theorem im_intCast (n : ℤ) : (n : ℂ*).im = 0 := rfl
@[simp, norm_cast] theorem re_ratCast (q : ℚ) : (q : ℂ*).re = q := rfl
@[simp, norm_cast] theorem im_ratCast (q : ℚ) : (q : ℂ*).im = 0 := rfl

@[simp]
theorem re_mul (z w : ℂ*) : (z * w).re = z.re * w.re - z.im * w.im := by
  let z' : QuadraticAlgebra ℝ* (-1) 0 := z
  let w' : QuadraticAlgebra ℝ* (-1) 0 := w
  change QuadraticAlgebra.re (z' * w') = _
  rw [QuadraticAlgebra.re_mul]
  change z.re * w.re + (-1) * z.im * w.im = z.re * w.re - z.im * w.im
  ring

@[simp]
theorem im_mul (z w : ℂ*) : (z * w).im = z.re * w.im + z.im * w.re := by
  let z' : QuadraticAlgebra ℝ* (-1) 0 := z
  let w' : QuadraticAlgebra ℝ* (-1) 0 := w
  change QuadraticAlgebra.im (z' * w') = _
  rw [QuadraticAlgebra.im_mul]
  change z.re * w.im + z.im * w.re + 0 * z.im * w.im = z.re * w.im + z.im * w.re
  ring

@[simp]
theorem re_star (z : ℂ*) : (star z).re = z.re := by
  let z' : QuadraticAlgebra ℝ* (-1) 0 := z
  change QuadraticAlgebra.re (star z') = _
  rw [QuadraticAlgebra.re_star]
  change z.re + 0 * z.im = z.re
  ring

@[simp] theorem im_star (z : ℂ*) : (star z).im = -z.im := rfl
@[simp] theorem star_mk (x y : ℝ*) : star (mk x y) = mk x (-y) := by ext <;> simp

@[simp, norm_cast] theorem ofHyperreal_zero : ((0 : ℝ*) : ℂ*) = 0 := rfl
@[simp, norm_cast] theorem ofHyperreal_one : ((1 : ℝ*) : ℂ*) = 1 := rfl
@[simp, norm_cast] theorem ofHyperreal_eq_zero {x : ℝ*} : (x : ℂ*) = 0 ↔ x = 0 := ofHyperreal_inj
@[simp, norm_cast] theorem ofHyperreal_eq_one {x : ℝ*} : (x : ℂ*) = 1 ↔ x = 1 := ofHyperreal_inj
@[simp, norm_cast] theorem ofHyperreal_add (x y : ℝ*) : ((x + y : ℝ*) : ℂ*) = x + y :=
  (algebraMap ℝ* ℂ*).map_add x y
@[simp, norm_cast] theorem ofHyperreal_neg (x : ℝ*) : ((-x : ℝ*) : ℂ*) = -x :=
  (algebraMap ℝ* ℂ*).map_neg x
@[simp, norm_cast] theorem ofHyperreal_sub (x y : ℝ*) : ((x - y : ℝ*) : ℂ*) = x - y :=
  (algebraMap ℝ* ℂ*).map_sub x y
@[simp, norm_cast] theorem ofHyperreal_mul (x y : ℝ*) : ((x * y : ℝ*) : ℂ*) = x * y :=
  (algebraMap ℝ* ℂ*).map_mul x y
@[simp, norm_cast] theorem ofHyperreal_inv (x : ℝ*) : ((x⁻¹ : ℝ*) : ℂ*) = (x : ℂ*)⁻¹ :=
  map_inv₀ (algebraMap ℝ* ℂ*) x
@[simp, norm_cast] theorem ofHyperreal_div (x y : ℝ*) : ((x / y : ℝ*) : ℂ*) = x / y :=
  map_div₀ (algebraMap ℝ* ℂ*) x y
@[simp, norm_cast] theorem ofHyperreal_pow (x : ℝ*) (n : ℕ) : ((x ^ n : ℝ*) : ℂ*) = (x : ℂ*) ^ n :=
  map_pow (algebraMap ℝ* ℂ*) x n
@[simp, norm_cast] theorem ofHyperreal_natCast (n : ℕ) : ((n : ℝ*) : ℂ*) = n :=
  map_natCast (algebraMap ℝ* ℂ*) n
@[simp, norm_cast] theorem ofHyperreal_intCast (n : ℤ) : ((n : ℝ*) : ℂ*) = n :=
  map_intCast (algebraMap ℝ* ℂ*) n
@[simp, norm_cast] theorem ofHyperreal_ratCast (q : ℚ) : ((q : ℝ*) : ℂ*) = q :=
  map_ratCast (algebraMap ℝ* ℂ*) q
/-- Conjugation fixes hyperreal elements embedded in `ℂ*`. -/
@[simp] theorem star_ofHyperreal (x : ℝ*) : star (x : ℂ*) = x := by ext <;> simp

/-- The hypercomplex imaginary unit `i = ⟨0, 1⟩`. -/
def I : ℂ* := mk 0 1

theorem I_def : I = mk 0 1 := rfl
@[simp] theorem re_I : I.re = 0 := rfl
@[simp] theorem im_I : I.im = 1 := rfl
@[simp] theorem I_mul_I : I * I = -1 := by ext <;> simp
@[simp] theorem I_sq : I ^ 2 = -1 := by rw [pow_two, I_mul_I]
@[simp] theorem I_ne_zero : I ≠ 0 := fun h ↦ one_ne_zero (congrArg im h)
@[simp] theorem star_I : star I = -I := by ext <;> simp
/-- Multiplying `z : ℂ*` on the left by `I` yields `mk (-z.im) z.re`. -/
theorem I_mul (z : ℂ*) : I * z = mk (-z.im) z.re := by ext <;> simp
/-- Multiplying `z : ℂ*` on the right by `I` yields `mk (-z.im) z.re`. -/
theorem mul_I (z : ℂ*) : z * I = mk (-z.im) z.re := by ext <;> simp
@[simp] theorem div_I (z : ℂ*) : z / I = -(z * I) :=
  (div_eq_iff I_ne_zero).mpr (by rw [neg_mul, mul_assoc, I_mul_I, mul_neg_one, neg_neg])
@[simp] theorem inv_I : I⁻¹ = -I := by rw [inv_eq_one_div, div_I, one_mul]
@[simp] theorem re_add_im_mul_I (z : ℂ*) : (z.re : ℂ*) + (z.im : ℂ*) * I = z := by ext <;> simp

/-! ### Embedding of `ℂ` into `ℂ*` -/

/-- Canonical embedding of the standard complex numbers `ℂ` into the hypercomplex numbers `ℂ*`. -/
@[coe]
def ofComplex (z : ℂ) : ℂ* := mk (z.re : ℝ*) (z.im : ℝ*)

/-- Transitive coercion from `ℂ` to `ℂ*` via `Hypercomplex.ofComplex`. -/
instance : CoeTC ℂ ℂ* := ⟨ofComplex⟩

theorem ofComplex_def (z : ℂ) : (z : ℂ*) = mk (z.re : ℝ*) (z.im : ℝ*) := rfl
@[simp, norm_cast, grind =] theorem re_ofComplex (z : ℂ) : (z : ℂ*).re = z.re := rfl
@[simp, norm_cast, grind =] theorem im_ofComplex (z : ℂ) : (z : ℂ*).im = z.im := rfl

/-- The canonical ring homomorphism `ℂ →+* ℂ*`. -/
def ofComplexHom : ℂ →+* ℂ* where
  toFun := ofComplex
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp, grind =] theorem coe_ofComplexHom : (ofComplexHom : ℂ → ℂ*) = ofComplex := rfl
/-- The ring homomorphism `ofComplexHom : ℂ →+* ℂ*` is injective. -/
theorem ofComplexHom_injective : Function.Injective ofComplexHom := ofComplexHom.injective
/-- The canonical embedding `ofComplex : ℂ → ℂ*` is injective. -/
theorem ofComplex_injective : Function.Injective ofComplex := ofComplexHom_injective
@[simp, norm_cast] theorem ofComplex_inj {z w : ℂ} : (z : ℂ*) = w ↔ z = w :=
  ofComplex_injective.eq_iff
@[simp, norm_cast] theorem ofComplex_zero : ((0 : ℂ) : ℂ*) = 0 := rfl
@[simp, norm_cast] theorem ofComplex_one : ((1 : ℂ) : ℂ*) = 1 := rfl
@[simp, norm_cast] theorem ofComplex_eq_zero {z : ℂ} : (z : ℂ*) = 0 ↔ z = 0 := by
  rw [← ofComplex_zero, ofComplex_inj]
@[simp, norm_cast] theorem ofComplex_eq_one {z : ℂ} : (z : ℂ*) = 1 ↔ z = 1 := by
  rw [← ofComplex_one, ofComplex_inj]
@[simp, norm_cast] theorem ofComplex_I : (Complex.I : ℂ*) = I := by ext <;> simp
@[simp, norm_cast] theorem ofComplex_add (z w : ℂ) : ((z + w : ℂ) : ℂ*) = z + w :=
  ofComplexHom.map_add z w
@[simp, norm_cast] theorem ofComplex_neg (z : ℂ) : ((-z : ℂ) : ℂ*) = -z :=
  ofComplexHom.map_neg z
@[simp, norm_cast] theorem ofComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℂ*) = z - w :=
  ofComplexHom.map_sub z w
@[simp, norm_cast] theorem ofComplex_mul (z w : ℂ) : ((z * w : ℂ) : ℂ*) = z * w :=
  ofComplexHom.map_mul z w
@[simp, norm_cast] theorem ofComplex_inv (z : ℂ) : ((z⁻¹ : ℂ) : ℂ*) = (z : ℂ*)⁻¹ :=
  map_inv₀ ofComplexHom z
@[simp, norm_cast] theorem ofComplex_div (z w : ℂ) : ((z / w : ℂ) : ℂ*) = z / w :=
  map_div₀ ofComplexHom z w
@[simp, norm_cast] theorem ofComplex_pow (z : ℂ) (n : ℕ) : ((z ^ n : ℂ) : ℂ*) = (z : ℂ*) ^ n :=
  map_pow ofComplexHom z n
/-- The embedding `ℂ → ℂ*` commutes with conjugation (`star`). -/
@[norm_cast] theorem ofComplex_star (z : ℂ) : ((star z : ℂ) : ℂ*) = star (z : ℂ*) := by
  ext <;> simp
@[simp, norm_cast] theorem ofComplex_conj (z : ℂ) : ((conj z : ℂ) : ℂ*) = conj (z : ℂ*) :=
  ofComplex_star z
@[simp] theorem ofComplex_ofReal (r : ℝ) : (((r : ℂ) : ℂ*)) = ((r : ℝ*) : ℂ*) := rfl
@[simp, norm_cast] theorem ofComplex_natCast (n : ℕ) : ((n : ℂ) : ℂ*) = n :=
  map_natCast ofComplexHom n
@[simp, norm_cast] theorem ofComplex_intCast (n : ℤ) : ((n : ℂ) : ℂ*) = n :=
  map_intCast ofComplexHom n
@[simp, norm_cast] theorem ofComplex_ratCast (q : ℚ) : ((q : ℂ) : ℂ*) = q :=
  map_ratCast ofComplexHom q

/-! ### Hyperreal Norm-Squared, Modulus, Inversion, and Square Roots -/

/-- The hyperreal norm-squared `z ↦ z.re ^ 2 + z.im ^ 2` on `ℂ*`, as a `MonoidWithZeroHom`. -/
def normSq : ℂ* →*₀ ℝ* where
  toFun z := z.re ^ 2 + z.im ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by simp; ring

theorem normSq_def (z : ℂ*) : normSq z = z.re ^ 2 + z.im ^ 2 := rfl
@[simp] theorem normSq_mk (x y : ℝ*) : normSq (mk x y) = x ^ 2 + y ^ 2 := rfl
@[simp] theorem normSq_zero : normSq 0 = 0 := normSq.map_zero
@[simp] theorem normSq_one : normSq 1 = 1 := normSq.map_one
@[simp] theorem normSq_I : normSq I = 1 := by simp [normSq_def]
@[simp] theorem normSq_neg (z : ℂ*) : normSq (-z) = normSq z := by simp [normSq_def]
@[simp] theorem normSq_star (z : ℂ*) : normSq (star z) = normSq z := by simp [normSq_def]
/-- `normSq` is multiplicative: `normSq (z * w) = normSq z * normSq w`. -/
theorem normSq_mul (z w : ℂ*) : normSq (z * w) = normSq z * normSq w := normSq.map_mul z w
/-- `normSq` commutes with inversion (with `0⁻¹ = 0`). -/
theorem normSq_inv (z : ℂ*) : normSq z⁻¹ = (normSq z)⁻¹ := map_inv₀ normSq z
/-- `normSq` commutes with division (with `/ 0 = 0`). -/
theorem normSq_div (z w : ℂ*) : normSq (z / w) = normSq z / normSq w := map_div₀ normSq z w
/-- `normSq` commutes with natural-number powers. -/
theorem normSq_pow (z : ℂ*) (n : ℕ) : normSq (z ^ n) = normSq z ^ n := map_pow normSq z n
/-- The hyperreal norm-squared `normSq z` is nonnegative for all `z : ℂ*`. -/
theorem normSq_nonneg (z : ℂ*) : 0 ≤ normSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `normSq z = 0` if and only if `z = 0`. -/
theorem normSq_eq_zero {z : ℂ*} : normSq z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ext (sq_eq_zero_iff.mp (le_antisymm
    (h ▸ le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))) (sq_eq_zero_iff.mp
    (le_antisymm (h ▸ le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))), fun h ↦ h ▸ normSq_zero⟩

@[simp]
theorem normSq_pos {z : ℂ*} : 0 < normSq z ↔ z ≠ 0 :=
  (normSq_nonneg z).lt_iff_ne.trans (not_congr (eq_comm.trans normSq_eq_zero))

@[simp] theorem normSq_ofHyperreal (x : ℝ*) : normSq (x : ℂ*) = x ^ 2 := by simp [normSq_def]
@[simp] theorem normSq_ofComplex (z : ℂ) : normSq (z : ℂ*) = (Complex.normSq z : ℝ*) := by
  simp [normSq_def, Complex.normSq_apply, sq]

/-- Multiplying `z : ℂ*` by its conjugate equals `(normSq z : ℂ*)`. -/
theorem mul_star (z : ℂ*) : z * star z = (normSq z : ℂ*) := by
  ext <;> simp [normSq_def, sq, mul_comm]

/-- Expansion of `normSq (z + w)` as `normSq z + normSq w + 2 * (z * star w).re`. -/
theorem normSq_add (z w : ℂ*) :
    normSq (z + w) = normSq z + normSq w + 2 * (z * star w).re := by
  simp only [normSq_def, re_add, im_add, re_mul, re_star, im_star]; ring

/-- Multiplicative inverse formula `z⁻¹ = star z * (normSq z : ℂ*)⁻¹` (with `0⁻¹ = 0`). -/
theorem inv_def (z : ℂ*) : z⁻¹ = star z * (normSq z : ℂ*)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, mul_star, mul_inv_cancel₀ (ofHyperreal_ne.mpr (normSq_pos.mpr hz).ne')]

/-- Real part of `z⁻¹` as `z.re / normSq z` (vanishing when `z = 0`). -/
@[simp] theorem re_inv (z : ℂ*) : z⁻¹.re = z.re / normSq z := by
  rw [inv_def, ← ofHyperreal_inv, re_mul, re_star, im_star, re_ofHyperreal, im_ofHyperreal,
    mul_zero, sub_zero, div_eq_mul_inv]

/-- Imaginary part of `z⁻¹` as `-z.im / normSq z` (vanishing when `z = 0`). -/
@[simp] theorem im_inv (z : ℂ*) : z⁻¹.im = -z.im / normSq z := by
  rw [inv_def, ← ofHyperreal_inv, im_mul, re_star, im_star, re_ofHyperreal, im_ofHyperreal,
    mul_zero, zero_add, div_eq_mul_inv]

/-- Real part of the hypercomplex quotient `z / w` (with `/ 0 = 0`). -/
theorem div_re (z w : ℂ*) : (z / w).re = (z.re * w.re + z.im * w.im) / normSq w := by
  rw [div_eq_mul_inv, re_mul, re_inv, im_inv]; ring

/-- Imaginary part of the hypercomplex quotient `z / w` (with `/ 0 = 0`). -/
theorem div_im (z w : ℂ*) : (z / w).im = (z.im * w.re - z.re * w.im) / normSq w := by
  rw [div_eq_mul_inv, im_mul, re_inv, im_inv]; ring

/-- Hyperreal-valued modulus `|z| = √(z.re ^ 2 + z.im ^ 2) ∈ ℝ*` of `z : ℂ*`. -/
def abs (z : ℂ*) : ℝ* := TauCeti.RealClosure.nonnegSqrt (normSq_nonneg z)

theorem abs_def (z : ℂ*) : z.abs = TauCeti.RealClosure.nonnegSqrt (normSq_nonneg z) := rfl
/-- The hyperreal modulus `z.abs` is nonnegative. -/
theorem abs_nonneg (z : ℂ*) : 0 ≤ z.abs := by
  rw [abs_def]; exact TauCeti.RealClosure.nonnegSqrt_nonneg _
/-- Squaring the modulus `z.abs` recovers `z.normSq`. -/
@[simp] theorem abs_sq (z : ℂ*) : z.abs ^ 2 = z.normSq := by
  rw [abs_def]; exact TauCeti.RealClosure.sq_nonnegSqrt _
/-- `z.normSq` equals the square `z.abs ^ 2` of the modulus. -/
theorem normSq_eq_abs_sq (z : ℂ*) : z.normSq = z.abs ^ 2 := (abs_sq z).symm

/-- The modulus `z.abs` vanishes if and only if `z = 0`. -/
@[simp] theorem abs_eq_zero {z : ℂ*} : z.abs = 0 ↔ z = 0 :=
  ⟨fun h ↦ normSq_eq_zero.mp (by rw [← abs_sq z, h, sq_eq_zero_iff]),
   fun h ↦ by rw [h]; have h0 := abs_sq 0; rwa [normSq_zero, sq_eq_zero_iff] at h0⟩

@[simp] theorem abs_pos {z : ℂ*} : 0 < z.abs ↔ z ≠ 0 :=
  (abs_nonneg z).lt_iff_ne.trans (not_congr (eq_comm.trans abs_eq_zero))
/-- The modulus `z.abs` is nonzero if and only if `z ≠ 0`. -/
theorem abs_ne_zero {z : ℂ*} : z.abs ≠ 0 ↔ z ≠ 0 := abs_eq_zero.not
@[simp] theorem abs_zero : (0 : ℂ*).abs = 0 := abs_eq_zero.mpr rfl

private theorem eq_of_nonneg_sq {a b : ℝ*} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := (sq_eq_sq₀ ha hb).mp h

private theorem le_of_nonneg_sq {a b : ℝ*} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := (sq_le_sq₀ ha hb).mp h

@[simp] theorem abs_one : (1 : ℂ*).abs = 1 :=
  eq_of_nonneg_sq (abs_nonneg 1) zero_le_one (by simp)
@[simp] theorem abs_I : I.abs = 1 :=
  eq_of_nonneg_sq (abs_nonneg I) zero_le_one (by simp)
@[simp] theorem abs_neg (z : ℂ*) : (-z).abs = z.abs :=
  eq_of_nonneg_sq (abs_nonneg _) (abs_nonneg _) (by simp)
/-- Conjugation preserves the hyperreal modulus. -/
@[simp] theorem abs_star (z : ℂ*) : (star z).abs = z.abs :=
  eq_of_nonneg_sq (abs_nonneg _) (abs_nonneg _) (by simp)
/-- The hyperreal modulus on `ℂ*` is multiplicative: `(z * w).abs = z.abs * w.abs`. -/
@[simp] theorem abs_mul (z w : ℂ*) : (z * w).abs = z.abs * w.abs :=
  eq_of_nonneg_sq (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by rw [mul_pow, abs_sq, abs_sq, abs_sq, normSq_mul])
/-- The hyperreal modulus commutes with inversion (with `0⁻¹ = 0`). -/
@[simp] theorem abs_inv (z : ℂ*) : z⁻¹.abs = z.abs⁻¹ :=
  eq_of_nonneg_sq (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
    (by rw [inv_pow, abs_sq, abs_sq, normSq_inv])
@[simp] theorem abs_div (z w : ℂ*) : (z / w).abs = z.abs / w.abs := by
  rw [div_eq_mul_inv, abs_mul, abs_inv, div_eq_mul_inv]
@[simp] theorem abs_pow (z : ℂ*) (n : ℕ) : (z ^ n).abs = z.abs ^ n :=
  eq_of_nonneg_sq (abs_nonneg _) (pow_nonneg (abs_nonneg _) n)
    (by rw [← pow_mul, mul_comm n 2, pow_mul, abs_sq, abs_sq, normSq_pow])
/-- On embedded hyperreals `x : ℝ*`, the modulus `(x : ℂ*).abs` equals `|x|`. -/
@[simp] theorem abs_ofHyperreal (x : ℝ*) : (x : ℂ*).abs = |x| :=
  eq_of_nonneg_sq (abs_nonneg _) (_root_.abs_nonneg x) (by simp [sq_abs])
/-- On embedded complex numbers `z : ℂ`, `(z : ℂ*).abs` equals `(‖z‖ : ℝ*)`. -/
@[simp] theorem abs_ofComplex (z : ℂ) : (z : ℂ*).abs = (‖z‖ : ℝ*) := by
  refine eq_of_nonneg_sq (abs_nonneg _) (Hyperreal.coe_nonneg.mpr (norm_nonneg z)) ?_
  rw [abs_sq, normSq_ofComplex, Complex.normSq_eq_norm_sq]
  exact Hyperreal.coeRingHom.map_pow ‖z‖ 2

/-- The hyperreal absolute value `|z.re|` is at most `z.abs`. -/
theorem abs_re_le_abs (z : ℂ*) : |z.re| ≤ z.abs :=
  le_of_nonneg_sq (_root_.abs_nonneg z.re) (abs_nonneg z)
    (by rw [sq_abs, abs_sq, normSq_def]; exact le_add_of_nonneg_right (sq_nonneg z.im))

/-- The real part `z.re` is at most the modulus `z.abs`. -/
theorem re_le_abs (z : ℂ*) : z.re ≤ z.abs := (le_abs_self z.re).trans (abs_re_le_abs z)

/-- The hyperreal absolute value `|z.im|` is at most `z.abs`. -/
theorem abs_im_le_abs (z : ℂ*) : |z.im| ≤ z.abs :=
  le_of_nonneg_sq (_root_.abs_nonneg z.im) (abs_nonneg z)
    (by rw [sq_abs, abs_sq, normSq_def]; exact le_add_of_nonneg_left (sq_nonneg z.re))

/-- The imaginary part `z.im` is at most the modulus `z.abs`. -/
theorem im_le_abs (z : ℂ*) : z.im ≤ z.abs := (le_abs_self z.im).trans (abs_im_le_abs z)

/-- Triangle inequality for the hyperreal modulus on `ℂ*`. -/
theorem abs_add_le (z w : ℂ*) : (z + w).abs ≤ z.abs + w.abs := by
  refine le_of_nonneg_sq (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  rw [abs_sq, normSq_add, add_sq, abs_sq, abs_sq]
  have hre : (z * star w).re ≤ z.abs * w.abs :=
    (re_le_abs _).trans (by rw [abs_mul, abs_star])
  linarith

/-- Symmetry of the hyperreal modulus of a difference: `(z - w).abs = (w - z).abs`. -/
theorem abs_sub_comm (z w : ℂ*) : (z - w).abs = (w - z).abs := by rw [← neg_sub z w, abs_neg]

/-- Reverse triangle inequality `|z.abs - w.abs| ≤ (z - w).abs` on `ℂ*`. -/
theorem abs_sub_abs_le_abs_sub (z w : ℂ*) : |z.abs - w.abs| ≤ (z - w).abs := by
  rw [abs_le]
  have h1 : z.abs - w.abs ≤ (z - w).abs :=
    sub_le_iff_le_add.mpr (by simpa using abs_add_le (z - w) w)
  have h2 : w.abs - z.abs ≤ (z - w).abs :=
    sub_le_iff_le_add.mpr (by simpa [abs_sub_comm] using abs_add_le (w - z) z)
  exact ⟨by linarith, h1⟩

/-- The modulus `z.abs` is bounded above by `|z.re| + |z.im|`. -/
theorem abs_le_abs_re_add_abs_im (z : ℂ*) : z.abs ≤ |z.re| + |z.im| := by
  simpa [abs_mul, abs_ofHyperreal] using abs_add_le (z.re : ℂ*) ((z.im : ℂ*) * I)

/-- Principal square root on `ℂ*`, lifted from `QuadraticAlgebra.sqrt` over `ℝ*`. -/
def sqrt (z : ℂ*) : ℂ* := QuadraticAlgebra.sqrt z

theorem sqrt_def (z : ℂ*) : z.sqrt = QuadraticAlgebra.sqrt z := rfl
/-- Squaring the principal square root `z.sqrt` recovers `z`. -/
@[simp] theorem sq_sqrt (z : ℂ*) : z.sqrt ^ 2 = z := by
  rw [sqrt_def]; exact QuadraticAlgebra.sq_sqrt z
/-- The real part of the principal square root `z.sqrt` is nonnegative. -/
theorem re_sqrt_nonneg (z : ℂ*) : 0 ≤ z.sqrt.re := by
  rw [sqrt_def]; exact QuadraticAlgebra.re_sqrt_nonneg z
/-- If `0 ≤ z.im`, then the imaginary part `z.sqrt.im` is nonnegative. -/
theorem im_sqrt_nonneg_of_im_nonneg (z : ℂ*) (hz : 0 ≤ z.im) : 0 ≤ z.sqrt.im := by
  rw [sqrt_def]; exact QuadraticAlgebra.im_sqrt_nonneg_of_im_nonneg z hz
/-- If `z.im < 0`, then the imaginary part `z.sqrt.im` is nonpositive. -/
theorem im_sqrt_nonpos_of_im_neg (z : ℂ*) (hz : z.im < 0) : z.sqrt.im ≤ 0 := by
  rw [sqrt_def]; exact QuadraticAlgebra.im_sqrt_nonpos_of_im_neg z hz
/-- Uniqueness of `z.sqrt` among square roots `w` with `0 ≤ w.re` and matching `z.im` sign. -/
theorem sqrt_unique (z w : ℂ*) (hw_sq : w ^ 2 = z) (hw_re : 0 ≤ w.re)
    (hw_im : if 0 ≤ z.im then 0 ≤ w.im else w.im ≤ 0) : w = z.sqrt := by
  rw [sqrt_def]; exact QuadraticAlgebra.sqrt_unique z w hw_sq hw_re hw_im
@[simp] theorem sqrt_zero : sqrt 0 = 0 := (sqrt_unique 0 0 (by simp) le_rfl (by simp)).symm
@[simp] theorem sqrt_one : sqrt 1 = 1 := (sqrt_unique 1 1 (by simp) zero_le_one (by simp)).symm
@[simp] theorem sqrt_neg_one : sqrt (-1) = I := (sqrt_unique (-1) I I_sq le_rfl (by simp)).symm

/-- For `0 ≤ x` in `ℝ*`, `sqrt (x : ℂ*)` is the coerced `nonnegSqrt` of `x`. -/
theorem sqrt_ofHyperreal_nonneg {x : ℝ*} (hx : 0 ≤ x) :
    sqrt (x : ℂ*) = ((TauCeti.RealClosure.nonnegSqrt hx : ℝ*) : ℂ*) := by
  refine (sqrt_unique (x : ℂ*) ((TauCeti.RealClosure.nonnegSqrt hx : ℝ*) : ℂ*) ?_ ?_ ?_).symm
  · rw [← ofHyperreal_pow, TauCeti.RealClosure.sq_nonnegSqrt hx]
  · simp
  · simp

/-- For `x ≤ 0` in `ℝ*`, `sqrt (x : ℂ*)` equals `(nonnegSqrt (-x) : ℂ*) * I`. -/
theorem sqrt_ofHyperreal_nonpos {x : ℝ*} (hx : x ≤ 0) :
    sqrt (x : ℂ*) = ((TauCeti.RealClosure.nonnegSqrt (neg_nonneg.mpr hx) : ℝ*) : ℂ*) * I := by
  have hsq :
      (((TauCeti.RealClosure.nonnegSqrt (neg_nonneg.mpr hx) : ℝ*) : ℂ*) * I) ^ 2 = (x : ℂ*) := by
    rw [mul_pow, ← ofHyperreal_pow, TauCeti.RealClosure.sq_nonnegSqrt, I_sq, mul_neg_one,
      ← ofHyperreal_neg, neg_neg]
  refine (sqrt_unique (x : ℂ*) _ hsq ?_ ?_).symm <;> simp [TauCeti.RealClosure.nonnegSqrt_nonneg]

/-- Principal square root on `ℂ*` commutes with the canonical embedding `ℂ → ℂ*`. -/
@[simp]
theorem sqrt_ofComplex (z : ℂ) : (z : ℂ*).sqrt = (Complex.sqrt z : ℂ*) := by
  obtain ⟨w, hw⟩ := QuadraticAlgebra.equivComplex.surjective z
  have hsq_c : Complex.sqrt z ^ 2 = z := by
    rw [← hw, ← QuadraticAlgebra.equivComplex_sqrt, ← map_pow, QuadraticAlgebra.sq_sqrt]
  have hre : 0 ≤ ((Complex.sqrt z : ℂ) : ℂ*).re := by
    rw [re_ofComplex, ← hw, ← QuadraticAlgebra.equivComplex_sqrt, QuadraticAlgebra.re_equivComplex,
      Hyperreal.coe_nonneg]
    exact QuadraticAlgebra.re_sqrt_nonneg w
  have him : if 0 ≤ (z : ℂ*).im then 0 ≤ ((Complex.sqrt z : ℂ) : ℂ*).im
      else ((Complex.sqrt z : ℂ) : ℂ*).im ≤ 0 := by
    rw [im_ofComplex, im_ofComplex]
    by_cases hz : 0 ≤ z.im
    · have hwim : 0 ≤ w.im := by rwa [← QuadraticAlgebra.im_equivComplex w, hw]
      rw [ite_eq_left (Hyperreal.coe_nonneg.mpr hz), Hyperreal.coe_nonneg, ← hw,
        ← QuadraticAlgebra.equivComplex_sqrt, QuadraticAlgebra.im_equivComplex]
      exact QuadraticAlgebra.im_sqrt_nonneg_of_im_nonneg w hwim
    · have hwim : w.im < 0 := by
        rw [← QuadraticAlgebra.im_equivComplex w, hw]; exact lt_of_not_ge hz
      rw [ite_eq_right (fun h ↦ hz (Hyperreal.coe_nonneg.mp h)), ← Hyperreal.coe_zero,
        Hyperreal.coe_le_coe, ← hw, ← QuadraticAlgebra.equivComplex_sqrt,
        QuadraticAlgebra.im_equivComplex]
      exact QuadraticAlgebra.im_sqrt_nonpos_of_im_neg w hwim
  exact (sqrt_unique (z : ℂ*) (Complex.sqrt z : ℂ*) (by rw [← ofComplex_pow, hsq_c]) hre him).symm

/-! ### Sequential Ultrapower Realization and Transfer -/

/-- Construct a hypercomplex number from a sequence `ℕ → ℂ` via the canonical hyperfilter. -/
def ofSeq (f : ℕ → ℂ) : ℂ* :=
  mk (Hyperreal.ofSeq fun n ↦ (f n).re) (Hyperreal.ofSeq fun n ↦ (f n).im)

theorem ofSeq_def (f : ℕ → ℂ) :
    ofSeq f = mk (Hyperreal.ofSeq fun n ↦ (f n).re) (Hyperreal.ofSeq fun n ↦ (f n).im) := rfl
@[simp, grind =] theorem re_ofSeq (f : ℕ → ℂ) :
    (ofSeq f).re = Hyperreal.ofSeq fun n ↦ (f n).re := rfl
@[simp, grind =] theorem im_ofSeq (f : ℕ → ℂ) :
    (ofSeq f).im = Hyperreal.ofSeq fun n ↦ (f n).im := rfl

/-- `Hypercomplex.ofSeq` as a ring homomorphism `(ℕ → ℂ) →+* ℂ*`. -/
def ofSeqRingHom : (ℕ → ℂ) →+* ℂ* where
  toFun := ofSeq
  map_one' := rfl
  map_mul' f g := by
    apply Hypercomplex.ext
    · rw [re_mul, re_ofSeq, re_ofSeq, re_ofSeq, im_ofSeq, im_ofSeq]
      exact congrArg Hyperreal.ofSeq (funext fun n ↦ Complex.mul_re (f n) (g n))
    · rw [im_mul, im_ofSeq, re_ofSeq, im_ofSeq, im_ofSeq, re_ofSeq]
      exact congrArg Hyperreal.ofSeq (funext fun n ↦ Complex.mul_im (f n) (g n))
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem coe_ofSeqRingHom : (ofSeqRingHom : (ℕ → ℂ) → ℂ*) = ofSeq := rfl
@[simp] theorem ofSeq_zero : ofSeq (0 : ℕ → ℂ) = 0 := ofSeqRingHom.map_zero
@[simp] theorem ofSeq_one : ofSeq (1 : ℕ → ℂ) = 1 := ofSeqRingHom.map_one
@[simp] theorem ofSeq_add (f g : ℕ → ℂ) : ofSeq (f + g) = ofSeq f + ofSeq g :=
  ofSeqRingHom.map_add f g
@[simp] theorem ofSeq_neg (f : ℕ → ℂ) : ofSeq (-f) = -ofSeq f := ofSeqRingHom.map_neg f
@[simp] theorem ofSeq_sub (f g : ℕ → ℂ) : ofSeq (f - g) = ofSeq f - ofSeq g :=
  ofSeqRingHom.map_sub f g
@[simp] theorem ofSeq_mul (f g : ℕ → ℂ) : ofSeq (f * g) = ofSeq f * ofSeq g :=
  ofSeqRingHom.map_mul f g
@[simp] theorem ofSeq_pow (f : ℕ → ℂ) (n : ℕ) : ofSeq (f ^ n) = ofSeq f ^ n :=
  ofSeqRingHom.map_pow f n
/-- Constant sequences under `ofSeq` recover the standard embedding `ℂ → ℂ*`. -/
@[simp] theorem ofSeq_const (z : ℂ) : ofSeq (fun _ ↦ z) = (z : ℂ*) := rfl

/-- The sequential ultrapower map `ofSeq : (ℕ → ℂ) → ℂ*` is surjective. -/
theorem ofSeq_surjective : Function.Surjective ofSeq := by
  intro z
  obtain ⟨fx, hx⟩ := Hyperreal.ofSeq_surjective z.re
  obtain ⟨fy, hy⟩ := Hyperreal.ofSeq_surjective z.im
  exact ⟨fun n ↦ ⟨fx n, fy n⟩, by ext <;> simp [hx, hy]⟩

/-- Łoś equality criterion: `ofSeq f = ofSeq g` iff `f n = g n` `hyperfilter ℕ`-eventually. -/
theorem ofSeq_eq_ofSeq {f g : ℕ → ℂ} :
    ofSeq f = ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n = g n := by
  rw [Hypercomplex.ext_iff, re_ofSeq, im_ofSeq]
  change (↑(fun n ↦ (f n).re) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) =
      (↑(fun n ↦ (g n).re) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ∧
    (↑(fun n ↦ (f n).im) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) =
      (↑(fun n ↦ (g n).im) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ↔ _
  simp only [Germ.coe_eq]
  change (∀ᶠ n in hyperfilter ℕ, (f n).re = (g n).re) ∧
    (∀ᶠ n in hyperfilter ℕ, (f n).im = (g n).im) ↔ _
  rw [← eventually_and]
  exact eventually_congr (Eventually.of_forall fun n ↦ Complex.ext_iff.symm)

/-- Łoś disequality criterion: `ofSeq f ≠ ofSeq g` iff `f n ≠ g n` `hyperfilter ℕ`-eventually. -/
theorem ofSeq_ne_ofSeq {f g : ℕ → ℂ} :
    ofSeq f ≠ ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n ≠ g n := by
  rw [ne_eq, ofSeq_eq_ofSeq, Ultrafilter.eventually_not]

theorem ofSeq_eq_zero_iff {f : ℕ → ℂ} : ofSeq f = 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n = 0 := by
  simpa using ofSeq_eq_ofSeq (f := f) (g := 0)

theorem ofSeq_ne_zero_iff {f : ℕ → ℂ} : ofSeq f ≠ 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n ≠ 0 := by
  simpa using ofSeq_ne_ofSeq (f := f) (g := 0)

@[simp]
theorem ofSeq_inv (f : ℕ → ℂ) : ofSeq (fun n ↦ (f n)⁻¹) = (ofSeq f)⁻¹ := by
  by_cases hf : ofSeq f = 0
  · rw [hf, inv_zero, ofSeq_eq_zero_iff]
    filter_upwards [ofSeq_eq_zero_iff.mp hf] with n hn; simp [hn]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← ofSeq_mul, ← ofSeq_one, ofSeq_eq_ofSeq]
    filter_upwards [ofSeq_ne_zero_iff.mp hf] with n hn; exact mul_inv_cancel₀ hn

@[simp]
theorem ofSeq_div (f g : ℕ → ℂ) : ofSeq (fun n ↦ f n / g n) = ofSeq f / ofSeq g := by
  simp_rw [div_eq_mul_inv]
  exact (ofSeq_mul f (fun n ↦ (g n)⁻¹)).trans (by rw [ofSeq_inv])

/-- Conjugation commutes with `ofSeq`. -/
@[simp] theorem star_ofSeq (f : ℕ → ℂ) : star (ofSeq f) = ofSeq (fun n ↦ star (f n)) := by
  apply Hypercomplex.ext
  · rw [re_star, re_ofSeq, re_ofSeq]; rfl
  · rw [im_star, im_ofSeq, im_ofSeq]; rfl

/-- `normSq (ofSeq f)` equals the hyperreal sequence `Hyperreal.ofSeq (Complex.normSq ∘ f)`. -/
@[simp]
theorem normSq_ofSeq (f : ℕ → ℂ) :
    normSq (ofSeq f) = Hyperreal.ofSeq (fun n ↦ Complex.normSq (f n)) := by
  rw [normSq_def, re_ofSeq, im_ofSeq]
  exact congrArg Hyperreal.ofSeq (funext fun n ↦ by simp [Complex.normSq_apply, sq])

/-- Modulus `(ofSeq f).abs` equals the hyperreal sequence `Hyperreal.ofSeq (fun n ↦ ‖f n‖)`. -/
@[simp]
theorem abs_ofSeq (f : ℕ → ℂ) : (ofSeq f).abs = Hyperreal.ofSeq (fun n ↦ ‖f n‖) := by
  refine eq_of_nonneg_sq (abs_nonneg _)
    (Germ.coe_nonneg.mpr (Eventually.of_forall fun n ↦ norm_nonneg (f n))) ?_
  rw [abs_sq, normSq_ofSeq]
  exact congrArg Hyperreal.ofSeq (funext fun n ↦ (Complex.sq_norm (f n)).symm)

/-- Principal square root commutes with `ofSeq`. -/
theorem sqrt_ofSeq (f : ℕ → ℂ) : (ofSeq f).sqrt = ofSeq (fun n ↦ Complex.sqrt (f n)) := by
  have hsq : (ofSeq (fun n ↦ Complex.sqrt (f n))) ^ 2 = ofSeq f := by
    rw [← ofSeq_pow, ofSeq_eq_ofSeq]
    exact Eventually.of_forall fun n ↦
      ofComplex_injective (by simp [ofComplex_pow, ← sqrt_ofComplex, sq_sqrt])
  have hre : 0 ≤ (ofSeq (fun n ↦ Complex.sqrt (f n))).re := by
    rw [re_ofSeq]
    exact Germ.coe_nonneg.mpr (Eventually.of_forall fun n ↦ by
      have h := re_sqrt_nonneg (f n : ℂ*)
      rwa [sqrt_ofComplex, re_ofComplex, Hyperreal.coe_nonneg] at h)
  have him : if 0 ≤ (ofSeq f).im then 0 ≤ (ofSeq (fun n ↦ Complex.sqrt (f n))).im
      else (ofSeq (fun n ↦ Complex.sqrt (f n))).im ≤ 0 := by
    split_ifs with h0
    · rw [im_ofSeq]
      have hf : ∀ᶠ n in hyperfilter ℕ, 0 ≤ (f n).im := Germ.coe_nonneg.mp h0
      change (↑(fun _ : ℕ ↦ (0 : ℝ)) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ≤
        (↑(fun n ↦ (Complex.sqrt (f n)).im) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
      rw [Germ.coe_le]
      filter_upwards [hf] with n hn
      have h := im_sqrt_nonneg_of_im_nonneg (f n : ℂ*) (Hyperreal.coe_nonneg.mpr hn)
      rwa [sqrt_ofComplex, im_ofComplex, Hyperreal.coe_nonneg] at h
    · rw [im_ofSeq]
      have hlt : (ofSeq f).im < 0 := lt_of_not_ge h0
      have hf : ∀ᶠ n in hyperfilter ℕ, (f n).im < 0 := Germ.coe_lt.mp hlt
      change (Hyperreal.ofSeq fun n ↦ (Complex.sqrt (f n)).im) ≤ Hyperreal.ofSeq (fun _ ↦ 0)
      rw [Hyperreal.ofSeq_le_ofSeq]
      filter_upwards [hf] with n hn
      have h := im_sqrt_nonpos_of_im_neg (f n : ℂ*) (Hyperreal.coe_lt_coe.mpr hn)
      rwa [sqrt_ofComplex, im_ofComplex, ← Hyperreal.coe_zero, Hyperreal.coe_le_coe] at h
  exact (sqrt_unique (ofSeq f) _ hsq hre him).symm

/-- Canonical ring homomorphism from the sequential complex ultrapower to `ℂ*`. -/
def ofGermRingHom : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ →+* ℂ* where
  toFun g := Germ.liftOn g ofSeq fun _ _ h ↦ ofSeq_eq_ofSeq.mpr h
  map_one' := ofSeq_one
  map_mul' g₁ g₂ := Germ.inductionOn₂ g₁ g₂ fun f₁ f₂ ↦ by
    rw [← Germ.coe_mul]
    change ofSeq (f₁ * f₂) = ofSeq f₁ * ofSeq f₂
    exact ofSeq_mul f₁ f₂
  map_zero' := ofSeq_zero
  map_add' g₁ g₂ := Germ.inductionOn₂ g₁ g₂ fun f₁ f₂ ↦ by
    rw [← Germ.coe_add]
    change ofSeq (f₁ + f₂) = ofSeq f₁ + ofSeq f₂
    exact ofSeq_add f₁ f₂

/-- Canonical ring isomorphism `ℂ* ≃+* Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ`. -/
def equivGerm : ℂ* ≃+* Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ :=
  (RingEquiv.ofBijective ofGermRingHom
    ⟨fun g₁ g₂ h ↦ Germ.inductionOn₂ g₁ g₂ (fun _ _ h' ↦
        Germ.coe_eq.mpr (ofSeq_eq_ofSeq.mp h')) h,
     fun z ↦ let ⟨f, hf⟩ := ofSeq_surjective z; ⟨(f : Germ _ ℂ), hf⟩⟩).symm

@[simp, grind =] theorem equivGerm_ofSeq (f : ℕ → ℂ) :
    equivGerm (ofSeq f) = (f : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ) :=
  (RingEquiv.symm_apply_eq _).mpr rfl

@[simp, grind =] theorem equivGerm_symm_coe (f : ℕ → ℂ) :
    equivGerm.symm (f : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ) = ofSeq f := rfl

@[simp] theorem equivGerm_ofComplex (z : ℂ) :
    equivGerm (z : ℂ*) = (z : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ) := equivGerm_ofSeq _

@[simp] theorem equivGerm_I :
    equivGerm I = (Complex.I : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ) := by
  simpa using equivGerm_ofComplex Complex.I

/-- Evaluating a polynomial `p : ℂ[X]` at `ofSeq f` gives `ofSeq (fun n ↦ p.eval (f n))`. -/
theorem eval₂_ofComplexHom_ofSeq (p : ℂ[X]) (f : ℕ → ℂ) :
    p.eval₂ ofComplexHom (ofSeq f) = ofSeq (fun n ↦ p.eval (f n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.eval_add, hp, hq]
    exact (ofSeq_add _ _).symm
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, coe_ofComplexHom,
      ← ofSeq_const, ← ofSeq_pow, ← ofSeq_mul]
    rfl

/-! ### Nonstandard Classification, Halos, Galaxies, and Standard Part -/

/-- `z : ℂ*` is *infinitesimal* if `z.abs` lies in a strictly positive Archimedean class. -/
def IsInfinitesimal (z : ℂ*) : Prop := 0 < ArchimedeanClass.mk z.abs

/-- `z : ℂ*` is *finite* (or *limited*) if `z.abs` lies in a nonnegative Archimedean class. -/
def IsFinite (z : ℂ*) : Prop := 0 ≤ ArchimedeanClass.mk z.abs

/-- `z : ℂ*` is *infinite* if `z.abs` lies in a strictly negative Archimedean class. -/
def IsInfinite (z : ℂ*) : Prop := ArchimedeanClass.mk z.abs < 0

theorem isInfinitesimal_def (z : ℂ*) : IsInfinitesimal z ↔ 0 < ArchimedeanClass.mk z.abs := Iff.rfl
theorem isFinite_def (z : ℂ*) : IsFinite z ↔ 0 ≤ ArchimedeanClass.mk z.abs := Iff.rfl
theorem isInfinite_def (z : ℂ*) : IsInfinite z ↔ ArchimedeanClass.mk z.abs < 0 := Iff.rfl

/-- The Archimedean class of `z.abs` equals `min (mk z.re) (mk z.im)`. -/
@[simp]
theorem archimedeanClassMk_abs (z : ℂ*) :
    ArchimedeanClass.mk z.abs = min (ArchimedeanClass.mk z.re) (ArchimedeanClass.mk z.im) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact ArchimedeanClass.mk_le_mk_of_abs
      (by simpa [_root_.abs_of_nonneg (abs_nonneg z)] using abs_re_le_abs z)
  · exact ArchimedeanClass.mk_le_mk_of_abs
      (by simpa [_root_.abs_of_nonneg (abs_nonneg z)] using abs_im_le_abs z)
  · have h1 := ArchimedeanClass.min_le_mk_add |z.re| |z.im|
    simp only [ArchimedeanClass.mk_abs] at h1
    have h2 : ArchimedeanClass.mk (|z.re| + |z.im|) ≤ ArchimedeanClass.mk z.abs := by
      refine ArchimedeanClass.mk_le_mk_of_abs ?_
      rw [_root_.abs_of_nonneg (abs_nonneg z),
        _root_.abs_of_nonneg (add_nonneg (_root_.abs_nonneg z.re) (_root_.abs_nonneg z.im))]
      exact abs_le_abs_re_add_abs_im z
    exact h1.trans h2

/-- `z : ℂ*` is infinitesimal iff both `z.re` and `z.im` are infinitesimal. -/
theorem isInfinitesimal_iff_re_im {z : ℂ*} :
    IsInfinitesimal z ↔ 0 < ArchimedeanClass.mk z.re ∧ 0 < ArchimedeanClass.mk z.im := by
  simp [isInfinitesimal_def, lt_min_iff]

/-- `z : ℂ*` is finite iff both `z.re` and `z.im` are finite. -/
theorem isFinite_iff_re_im {z : ℂ*} :
    IsFinite z ↔ 0 ≤ ArchimedeanClass.mk z.re ∧ 0 ≤ ArchimedeanClass.mk z.im := by
  simp [isFinite_def, le_min_iff]

/-- `z : ℂ*` is infinite iff at least one of `z.re` or `z.im` is infinite. -/
theorem isInfinite_iff_re_im {z : ℂ*} :
    IsInfinite z ↔ ArchimedeanClass.mk z.re < 0 ∨ ArchimedeanClass.mk z.im < 0 := by
  simp [isInfinite_def, min_lt_iff]

theorem isFinite_iff_not_isInfinite {z : ℂ*} : IsFinite z ↔ ¬IsInfinite z := not_lt.symm
theorem isInfinite_iff_not_isFinite {z : ℂ*} : IsInfinite z ↔ ¬IsFinite z := not_le.symm

/-- `z : ℂ*` is infinitesimal iff `z.abs < r` for every positive real `r : ℝ`. -/
theorem isInfinitesimal_iff_forall_lt {z : ℂ*} :
    IsInfinitesimal z ↔ ∀ r : ℝ, 0 < r → z.abs < r := by
  refine ⟨fun hz r hr ↦ by simpa using
      ArchimedeanClass.lt_of_pos_of_archimedean Hyperreal.coeRingHom hz hr, fun hz ↦ ?_⟩
  have h1 : z.abs < (1 : ℝ*) := by simpa using hz 1 zero_lt_one
  have hnonneg : 0 ≤ ArchimedeanClass.mk z.abs :=
    ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom (r := 0) (s := 1)
      (by simpa using abs_nonneg z) h1.le
  refine hnonneg.lt_of_ne' fun heq ↦ ?_
  have hstd : 0 < ArchimedeanClass.stdPart z.abs :=
    (ArchimedeanClass.stdPart_nonneg (abs_nonneg z)).lt_of_ne'
      (by rw [ne_eq, ArchimedeanClass.stdPart_eq_zero]; exact not_not.mpr heq)
  exact ((ArchimedeanClass.lt_of_lt_stdPart Hyperreal.coeRingHom hnonneg
    (half_lt_self hstd)).trans (hz (ArchimedeanClass.stdPart z.abs / 2) (half_pos hstd))).false

/-- `z : ℂ*` is finite iff `z.abs < r` for some real `r : ℝ`. -/
theorem isFinite_iff_exists_lt {z : ℂ*} : IsFinite z ↔ ∃ r : ℝ, z.abs < r := by
  refine ⟨fun hz ↦ ?_, fun ⟨r, hr⟩ ↦
    ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom (r := 0) (s := r)
      (by simpa using abs_nonneg z) hr.le⟩
  obtain ⟨n, hn⟩ := ArchimedeanClass.exists_nat_gt_of_mk_nonneg hz
  exact ⟨(n : ℝ), by exact_mod_cast hn⟩

/-- `z : ℂ*` is finite iff `z.abs ≤ n` for some natural number `n : ℕ`. -/
theorem isFinite_iff_exists_nat_le {z : ℂ*} : IsFinite z ↔ ∃ n : ℕ, z.abs ≤ n :=
  ⟨ArchimedeanClass.exists_nat_ge_of_mk_nonneg, fun ⟨n, hn⟩ ↦
    ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom (r := 0) (s := n)
      (by simpa using abs_nonneg z) (by simpa using hn)⟩

/-- `z : ℂ*` is infinite iff `(r : ℝ*) < z.abs` for every real `r : ℝ`. -/
theorem isInfinite_iff_forall_lt {z : ℂ*} : IsInfinite z ↔ ∀ r : ℝ, (r : ℝ*) < z.abs := by
  rw [isInfinite_iff_not_isFinite, isFinite_iff_exists_lt]
  push Not
  exact ⟨fun h r ↦ (Hyperreal.coe_lt_coe.mpr (lt_add_one r)).trans_le (h (r + 1)),
    fun h r ↦ (h r).le⟩

@[simp] theorem isInfinitesimal_ofHyperreal {x : ℝ*} :
    IsInfinitesimal (x : ℂ*) ↔ 0 < ArchimedeanClass.mk x := by simp [isInfinitesimal_def]
@[simp] theorem isFinite_ofHyperreal {x : ℝ*} :
    IsFinite (x : ℂ*) ↔ 0 ≤ ArchimedeanClass.mk x := by simp [isFinite_def]
@[simp] theorem isInfinite_ofHyperreal {x : ℝ*} :
    IsInfinite (x : ℂ*) ↔ ArchimedeanClass.mk x < 0 := by simp [isInfinite_def]
@[simp] theorem isInfinitesimal_zero : IsInfinitesimal (0 : ℂ*) := by simp [isInfinitesimal_def]
/-- `1 : ℂ*` is not infinitesimal. -/
theorem not_isInfinitesimal_one : ¬IsInfinitesimal (1 : ℂ*) := by simp [isInfinitesimal_def]
@[simp] theorem isFinite_zero : IsFinite (0 : ℂ*) := by simp [isFinite_def]
@[simp] theorem isFinite_one : IsFinite (1 : ℂ*) := by simp [isFinite_def]
@[simp] theorem isFinite_I : IsFinite I := by simp [isFinite_def]

/-- No nonzero standard complex number `z : ℂ` embeds as an infinitesimal in `ℂ*`. -/
theorem not_isInfinitesimal_ofComplex_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ¬IsInfinitesimal (z : ℂ*) := by
  rw [isInfinitesimal_def, abs_ofComplex,
    Hyperreal.archimedeanClassMk_coe (norm_ne_zero_iff.mpr hz)]
  exact lt_irrefl 0

@[simp] theorem isFinite_ofComplex (z : ℂ) : IsFinite (z : ℂ*) := by
  rw [isFinite_def, abs_ofComplex]; exact Hyperreal.archimedeanClassMk_coe_nonneg ‖z‖

/-- Every infinitesimal hypercomplex number is finite. -/
theorem IsInfinitesimal.isFinite {z : ℂ*} (hz : IsInfinitesimal z) : IsFinite z := le_of_lt hz
/-- An infinitesimal hypercomplex number is not infinite. -/
theorem IsInfinitesimal.not_isInfinite {z : ℂ*} (hz : IsInfinitesimal z) : ¬IsInfinite z :=
  not_lt.mpr hz.isFinite
/-- Negation preserves finiteness in `ℂ*`. -/
theorem IsFinite.neg {z : ℂ*} (hz : IsFinite z) : IsFinite (-z) := by simpa [isFinite_def] using hz
/-- Conjugation preserves finiteness in `ℂ*`. -/
theorem IsFinite.star {z : ℂ*} (hz : IsFinite z) : IsFinite (star z) := by
  simpa [isFinite_def] using hz

private theorem mk_abs_add_le (z w : ℂ*) :
    min (ArchimedeanClass.mk z.abs) (ArchimedeanClass.mk w.abs) ≤
      ArchimedeanClass.mk (z + w).abs := by
  refine (ArchimedeanClass.min_le_mk_add z.abs w.abs).trans (ArchimedeanClass.mk_le_mk_of_abs ?_)
  rw [_root_.abs_of_nonneg (abs_nonneg _),
    _root_.abs_of_nonneg (add_nonneg (abs_nonneg z) (abs_nonneg w))]
  exact abs_add_le z w

/-- The sum of two finite hypercomplex numbers is finite. -/
theorem IsFinite.add {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) : IsFinite (z + w) :=
  (le_min hz hw).trans (mk_abs_add_le z w)
/-- The difference of two finite hypercomplex numbers is finite. -/
theorem IsFinite.sub {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) : IsFinite (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg
/-- The product of two finite hypercomplex numbers is finite. -/
theorem IsFinite.mul {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) : IsFinite (z * w) := by
  rw [isFinite_def, abs_mul, ArchimedeanClass.mk_mul]; exact add_nonneg hz hw
/-- Any natural power of a finite hypercomplex number is finite. -/
theorem IsFinite.pow {z : ℂ*} (hz : IsFinite z) (n : ℕ) : IsFinite (z ^ n) := by
  rw [isFinite_def, abs_pow, ArchimedeanClass.mk_pow]; exact nsmul_nonneg hz n

/-- Any finite sum of finite hypercomplex numbers is finite. -/
theorem isFinite_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ*) (hf : ∀ i ∈ s, IsFinite (f i)) :
    IsFinite (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Negation preserves infinitesimals in `ℂ*`. -/
theorem IsInfinitesimal.neg {z : ℂ*} (hz : IsInfinitesimal z) : IsInfinitesimal (-z) := by
  simpa [isInfinitesimal_def] using hz
/-- Conjugation preserves infinitesimals in `ℂ*`. -/
theorem IsInfinitesimal.star {z : ℂ*} (hz : IsInfinitesimal z) : IsInfinitesimal (star z) := by
  simpa [isInfinitesimal_def] using hz
/-- The sum of two infinitesimal hypercomplex numbers is infinitesimal. -/
theorem IsInfinitesimal.add {z w : ℂ*} (hz : IsInfinitesimal z) (hw : IsInfinitesimal w) :
    IsInfinitesimal (z + w) := (lt_min hz hw).trans_le (mk_abs_add_le z w)
/-- The difference of two infinitesimal hypercomplex numbers is infinitesimal. -/
theorem IsInfinitesimal.sub {z w : ℂ*} (hz : IsInfinitesimal z) (hw : IsInfinitesimal w) :
    IsInfinitesimal (z - w) := by rw [sub_eq_add_neg]; exact hz.add hw.neg
/-- The product of an infinitesimal and a finite element of `ℂ*` is infinitesimal. -/
theorem IsInfinitesimal.mul_of_isFinite {z w : ℂ*} (hz : IsInfinitesimal z) (hw : IsFinite w) :
    IsInfinitesimal (z * w) := by
  rw [isInfinitesimal_def, abs_mul, ArchimedeanClass.mk_mul]; exact add_pos_of_pos_of_nonneg hz hw
/-- The product of a finite and an infinitesimal element of `ℂ*` is infinitesimal. -/
theorem IsFinite.mul_of_isInfinitesimal {z w : ℂ*} (hz : IsFinite z) (hw : IsInfinitesimal w) :
    IsInfinitesimal (z * w) := by rw [mul_comm]; exact hw.mul_of_isFinite hz
/-- The product of two infinitesimal hypercomplex numbers is infinitesimal. -/
theorem IsInfinitesimal.mul {z w : ℂ*} (hz : IsInfinitesimal z) (hw : IsInfinitesimal w) :
    IsInfinitesimal (z * w) := hz.mul_of_isFinite hw.isFinite
/-- Any nonzero natural power `z ^ n` (`n ≠ 0`) of an infinitesimal is infinitesimal. -/
theorem IsInfinitesimal.pow {z : ℂ*} (hz : IsInfinitesimal z) {n : ℕ} (hn : n ≠ 0) :
    IsInfinitesimal (z ^ n) := by
  rw [isInfinitesimal_def, abs_pow, ArchimedeanClass.mk_pow]; exact nsmul_pos hz hn

/-- Every infinite hypercomplex number is nonzero. -/
theorem IsInfinite.ne_zero {z : ℂ*} (hz : IsInfinite z) : z ≠ 0 := fun h ↦ by
  rw [h, isInfinite_def, abs_zero, ArchimedeanClass.mk_zero] at hz
  exact not_lt_of_ge le_top hz

/-- Negation preserves infinite hypercomplex numbers. -/
theorem IsInfinite.neg {z : ℂ*} (hz : IsInfinite z) : IsInfinite (-z) := by
  simpa [isInfinite_def] using hz
/-- Conjugation preserves infinite hypercomplex numbers. -/
theorem IsInfinite.star {z : ℂ*} (hz : IsInfinite z) : IsInfinite (star z) := by
  simpa [isInfinite_def] using hz

/-- Adding a finite hypercomplex number to an infinite one yields an infinite number. -/
theorem IsInfinite.add_of_isFinite {z w : ℂ*} (hz : IsInfinite z) (hw : IsFinite w) :
    IsInfinite (z + w) := by
  by_contra h
  have hfin : IsFinite (z + w) := not_lt.mp h
  have hzfin : IsFinite z := by simpa only [add_sub_cancel_right] using hfin.sub hw
  rw [isInfinite_def] at hz
  exact not_le_of_gt hz hzfin

/-- For `z ≠ 0`, `z⁻¹` is infinitesimal iff `z` is infinite. -/
theorem isInfinitesimal_inv_iff_isInfinite {z : ℂ*} (hz : z ≠ 0) :
    IsInfinitesimal z⁻¹ ↔ IsInfinite z := by
  have htop : ArchimedeanClass.mk z.abs ≠ ⊤ :=
    ArchimedeanClass.mk_eq_top_iff.not.mpr (abs_ne_zero.mpr hz)
  rw [isInfinitesimal_def, isInfinite_def, abs_inv, ArchimedeanClass.mk_inv,
    LinearOrderedAddCommGroupWithTop.neg_pos, or_iff_left htop]

/-- For `z ≠ 0`, `z⁻¹` is infinite iff `z` is infinitesimal. -/
theorem isInfinite_inv_iff_isInfinitesimal {z : ℂ*} (hz : z ≠ 0) :
    IsInfinite z⁻¹ ↔ IsInfinitesimal z := by
  simpa using (isInfinitesimal_inv_iff_isInfinite (inv_ne_zero hz)).symm

/-- The product of an infinite and a non-infinitesimal element of `ℂ*` is infinite. -/
theorem IsInfinite.mul_of_not_isInfinitesimal {z w : ℂ*} (hz : IsInfinite z)
    (hw : ¬IsInfinitesimal w) : IsInfinite (z * w) := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw isInfinitesimal_zero
  have htop : ArchimedeanClass.mk w.abs ≠ ⊤ :=
    ArchimedeanClass.mk_eq_top_iff.not.mpr (abs_ne_zero.mpr hw0)
  have hwinv : IsFinite w⁻¹ := by
    rw [isFinite_def, abs_inv, ArchimedeanClass.mk_inv]
    calc (0 : ArchimedeanClass ℝ*)
        = ArchimedeanClass.mk w.abs + -ArchimedeanClass.mk w.abs :=
          (LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top htop).symm
      _ ≤ 0 + -ArchimedeanClass.mk w.abs := add_le_add (not_lt.mp hw) le_rfl
      _ = -ArchimedeanClass.mk w.abs := zero_add _
  by_contra h
  have hfin : IsFinite (z * w) := not_lt.mp h
  have hzfin : IsFinite z := by
    simpa only [mul_assoc, mul_inv_cancel₀ hw0, mul_one] using hfin.mul hwinv
  rw [isInfinite_def] at hz
  exact not_le_of_gt hz hzfin

/-- Any nonzero natural power `z ^ n` (`n ≠ 0`) of an infinite element is infinite. -/
theorem IsInfinite.pow {z : ℂ*} (hz : IsInfinite z) {n : ℕ} (hn : n ≠ 0) :
    IsInfinite (z ^ n) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using hz
    · rw [pow_succ]; exact (ih hk).mul_of_not_isInfinitesimal (fun hinf ↦ (hz.trans hinf).false)

/-- Two hypercomplex numbers are *infinitely close* (`z ≈ w`) if `z - w` is infinitesimal. -/
def InfinitelyClose (z w : ℂ*) : Prop := IsInfinitesimal (z - w)

theorem infinitelyClose_def (z w : ℂ*) : InfinitelyClose z w ↔ IsInfinitesimal (z - w) := Iff.rfl
/-- `InfinitelyClose` is reflexive. -/
theorem infinitelyClose_refl (z : ℂ*) : InfinitelyClose z z := by simp [infinitelyClose_def]
/-- `InfinitelyClose` is symmetric. -/
theorem infinitelyClose_symm {z w : ℂ*} (h : InfinitelyClose z w) : InfinitelyClose w z := by
  simpa [infinitelyClose_def, neg_sub] using h.neg
/-- `InfinitelyClose` is transitive. -/
theorem infinitelyClose_trans {z u w : ℂ*} (h1 : InfinitelyClose z u) (h2 : InfinitelyClose u w) :
    InfinitelyClose z w := by simpa [infinitelyClose_def, sub_add_sub_cancel] using h1.add h2
/-- `InfinitelyClose` is an equivalence relation on `ℂ*`. -/
theorem equivalence_infinitelyClose : Equivalence InfinitelyClose :=
  ⟨infinitelyClose_refl, @infinitelyClose_symm, @infinitelyClose_trans⟩

/-- `InfinitelyClose` is compatible with addition. -/
theorem infinitelyClose_add {z₁ z₂ w₁ w₂ : ℂ*} (h1 : InfinitelyClose z₁ w₁)
    (h2 : InfinitelyClose z₂ w₂) : InfinitelyClose (z₁ + z₂) (w₁ + w₂) := by
  rw [infinitelyClose_def, add_sub_add_comm]; exact h1.add h2

/-- `InfinitelyClose` is compatible with multiplication when `z₁` and `w₂` are finite. -/
theorem infinitelyClose_mul_of_isFinite {z₁ z₂ w₁ w₂ : ℂ*} (hz₁ : IsFinite z₁) (hw₂ : IsFinite w₂)
    (h1 : InfinitelyClose z₁ w₁) (h2 : InfinitelyClose z₂ w₂) :
    InfinitelyClose (z₁ * z₂) (w₁ * w₂) := by
  rw [infinitelyClose_def, show z₁ * z₂ - w₁ * w₂ = z₁ * (z₂ - w₂) + (z₁ - w₁) * w₂ by ring]
  exact (hz₁.mul_of_isInfinitesimal h2).add (h1.mul_of_isFinite hw₂)

/-- Two hypercomplex numbers lie in the *same galaxy* if their difference `z - w` is finite. -/
def SameGalaxy (z w : ℂ*) : Prop := IsFinite (z - w)

theorem sameGalaxy_def (z w : ℂ*) : SameGalaxy z w ↔ IsFinite (z - w) := Iff.rfl
/-- `SameGalaxy` is reflexive. -/
theorem sameGalaxy_refl (z : ℂ*) : SameGalaxy z z := by simp [sameGalaxy_def]
/-- `SameGalaxy` is symmetric. -/
theorem sameGalaxy_symm {z w : ℂ*} (h : SameGalaxy z w) : SameGalaxy w z := by
  simpa [sameGalaxy_def, neg_sub] using h.neg
/-- `SameGalaxy` is transitive. -/
theorem sameGalaxy_trans {z u w : ℂ*} (h1 : SameGalaxy z u) (h2 : SameGalaxy u w) :
    SameGalaxy z w := by simpa [sameGalaxy_def, sub_add_sub_cancel] using h1.add h2
/-- `SameGalaxy` is an equivalence relation on `ℂ*`. -/
theorem equivalence_sameGalaxy : Equivalence SameGalaxy :=
  ⟨sameGalaxy_refl, @sameGalaxy_symm, @sameGalaxy_trans⟩

/-- Complex standard part `stdPart z = ⟨stdPart z.re, stdPart z.im⟩` (`0` on infinite parts). -/
def stdPart (z : ℂ*) : ℂ := ⟨ArchimedeanClass.stdPart z.re, ArchimedeanClass.stdPart z.im⟩

theorem stdPart_def (z : ℂ*) :
    stdPart z = ⟨ArchimedeanClass.stdPart z.re, ArchimedeanClass.stdPart z.im⟩ := rfl
@[simp, grind =] theorem stdPart_re (z : ℂ*) : (stdPart z).re = ArchimedeanClass.stdPart z.re := rfl
@[simp, grind =] theorem stdPart_im (z : ℂ*) : (stdPart z).im = ArchimedeanClass.stdPart z.im := rfl
@[simp] theorem stdPart_zero : stdPart 0 = 0 := by apply Complex.ext <;> simp
@[simp] theorem stdPart_one : stdPart 1 = 1 := by apply Complex.ext <;> simp
@[simp] theorem stdPart_I : stdPart I = Complex.I := by apply Complex.ext <;> simp
/-- The standard part of a standard complex number `c : ℂ` is `c`. -/
@[simp] theorem stdPart_ofComplex (c : ℂ) : stdPart (c : ℂ*) = c := by apply Complex.ext <;> simp
@[simp] theorem stdPart_ofHyperreal (x : ℝ*) :
    stdPart (x : ℂ*) = (ArchimedeanClass.stdPart x : ℂ) := by apply Complex.ext <;> simp
@[simp] theorem stdPart_neg (z : ℂ*) : stdPart (-z) = -stdPart z := by apply Complex.ext <;> simp
@[simp] theorem stdPart_star (z : ℂ*) : stdPart (star z) = star (stdPart z) := by
  apply Complex.ext <;> simp

/-- The standard part of an infinitesimal element of `ℂ*` is `0`. -/
theorem stdPart_eq_zero_of_isInfinitesimal {z : ℂ*} (hz : IsInfinitesimal z) : stdPart z = 0 := by
  obtain ⟨hre, him⟩ := isInfinitesimal_iff_re_im.mp hz
  apply Complex.ext <;> simp [ArchimedeanClass.stdPart_eq_zero, hre.ne', him.ne']

/-- A finite hypercomplex number is infinitesimal iff its standard part is `0`. -/
theorem isInfinitesimal_iff_stdPart_eq_zero {z : ℂ*} (hz : IsFinite z) :
    IsInfinitesimal z ↔ stdPart z = 0 := by
  refine ⟨stdPart_eq_zero_of_isInfinitesimal, fun h ↦ ?_⟩
  obtain ⟨hre, him⟩ := isFinite_iff_re_im.mp hz
  have hre0 : ArchimedeanClass.stdPart z.re = 0 := congrArg Complex.re h
  have him0 : ArchimedeanClass.stdPart z.im = 0 := congrArg Complex.im h
  rw [ArchimedeanClass.stdPart_eq_zero] at hre0 him0
  exact isInfinitesimal_iff_re_im.mpr ⟨hre.lt_of_ne' hre0, him.lt_of_ne' him0⟩

/-- Standard part preserves addition of finite elements of `ℂ*`. -/
theorem stdPart_add {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) :
    stdPart (z + w) = stdPart z + stdPart w := by
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  obtain ⟨hwr, hwi⟩ := isFinite_iff_re_im.mp hw
  apply Complex.ext <;> simp [ArchimedeanClass.stdPart_add, hzr, hzi, hwr, hwi]

/-- Standard part preserves subtraction of finite elements of `ℂ*`. -/
theorem stdPart_sub {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) :
    stdPart (z - w) = stdPart z - stdPart w := by
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  obtain ⟨hwr, hwi⟩ := isFinite_iff_re_im.mp hw
  apply Complex.ext <;> simp [ArchimedeanClass.stdPart_sub, hzr, hzi, hwr, hwi]

/-- Standard part preserves multiplication of finite elements of `ℂ*`. -/
theorem stdPart_mul {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) :
    stdPart (z * w) = stdPart z * stdPart w := by
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  obtain ⟨hwr, hwi⟩ := isFinite_iff_re_im.mp hw
  apply Complex.ext
  · simp only [stdPart_re, stdPart_im, re_mul, Complex.mul_re]
    rw [ArchimedeanClass.stdPart_sub (by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hzr hwr)
        (by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hzi hwi),
      ArchimedeanClass.stdPart_mul hzr hwr, ArchimedeanClass.stdPart_mul hzi hwi]
  · simp only [stdPart_re, stdPart_im, im_mul, Complex.mul_im]
    rw [ArchimedeanClass.stdPart_add (by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hzr hwi)
        (by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hzi hwr),
      ArchimedeanClass.stdPart_mul hzr hwi, ArchimedeanClass.stdPart_mul hzi hwr]

/-- Standard part preserves natural powers of finite elements of `ℂ*`. -/
theorem stdPart_pow {z : ℂ*} (hz : IsFinite z) (n : ℕ) : stdPart (z ^ n) = stdPart z ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, stdPart_mul (hz.pow k) hz, ih]

/-- Standard part commutes with finite sums of finite elements of `ℂ*`. -/
theorem stdPart_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ*) (hf : ∀ i ∈ s, IsFinite (f i)) :
    stdPart (∑ i ∈ s, f i) = ∑ i ∈ s, stdPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      stdPart_add (hf a (Finset.mem_insert_self a s))
        (isFinite_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem isFinite_and_stdPart_ne_zero_iff {z : ℂ*} :
    IsFinite z ∧ stdPart z ≠ 0 ↔ ArchimedeanClass.mk z.abs = 0 := by
  refine ⟨fun ⟨hz, hne⟩ ↦ le_antisymm (not_lt.mp fun hinf ↦
      hne (stdPart_eq_zero_of_isInfinitesimal hinf)) hz, fun h0 ↦
    ⟨h0.ge, fun hstd ↦ ((isInfinitesimal_iff_stdPart_eq_zero h0.ge).mpr hstd).ne' h0⟩⟩

/-- For finite `z : ℂ*` with `stdPart z ≠ 0`, `stdPart z⁻¹ = (stdPart z)⁻¹`. -/
theorem stdPart_inv {z : ℂ*} (hz : IsFinite z) (h0 : stdPart z ≠ 0) :
    stdPart z⁻¹ = (stdPart z)⁻¹ := by
  have hmk0 : ArchimedeanClass.mk z.abs = 0 := isFinite_and_stdPart_ne_zero_iff.mp ⟨hz, h0⟩
  have hnsq_neg : 0 ≤ -ArchimedeanClass.mk (normSq z) := by
    rw [normSq_eq_abs_sq, ArchimedeanClass.mk_pow, hmk0, nsmul_zero, neg_zero]
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  have hstd_nsq : ArchimedeanClass.stdPart (normSq z) = Complex.normSq (stdPart z) := by
    rw [normSq_def, ArchimedeanClass.stdPart_add
        (by rw [ArchimedeanClass.mk_pow]; exact nsmul_nonneg hzr 2)
        (by rw [ArchimedeanClass.mk_pow]; exact nsmul_nonneg hzi 2),
      pow_two, pow_two, ArchimedeanClass.stdPart_mul hzr hzr,
      ArchimedeanClass.stdPart_mul hzi hzi, Complex.normSq_apply, stdPart_re, stdPart_im]
  apply Complex.ext
  · rw [stdPart_re, re_inv, ArchimedeanClass.stdPart_div hzr hnsq_neg, hstd_nsq,
      Complex.inv_re, stdPart_re]
  · rw [stdPart_im, im_inv,
      ArchimedeanClass.stdPart_div (by simpa [ArchimedeanClass.mk_neg] using hzi) hnsq_neg,
      ArchimedeanClass.stdPart_neg, hstd_nsq, Complex.inv_im, stdPart_im]

/-- For finite `z, w : ℂ*` with `stdPart w ≠ 0`, `stdPart (z / w) = stdPart z / stdPart w`. -/
theorem stdPart_div {z w : ℂ*} (hz : IsFinite z) (hw : IsFinite w) (hw0 : stdPart w ≠ 0) :
    stdPart (z / w) = stdPart z / stdPart w := by
  have hwinv : IsFinite w⁻¹ := by
    rw [isFinite_def, abs_inv, ArchimedeanClass.mk_inv,
      isFinite_and_stdPart_ne_zero_iff.mp ⟨hw, hw0⟩, neg_zero]
  rw [div_eq_mul_inv, stdPart_mul hz hwinv, stdPart_inv hw hw0, div_eq_mul_inv]

/-- Every finite `z : ℂ*` is infinitely close to `(stdPart z : ℂ*)`. -/
theorem infinitelyClose_stdPart {z : ℂ*} (hz : IsFinite z) :
    InfinitelyClose z (stdPart z : ℂ*) := by
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  rw [infinitelyClose_def, isInfinitesimal_iff_re_im, re_sub, im_sub, re_ofComplex, im_ofComplex,
    stdPart_re, stdPart_im]
  exact ⟨ArchimedeanClass.mk_sub_stdPart_pos Hyperreal.coeRingHom hzr,
    ArchimedeanClass.mk_sub_stdPart_pos Hyperreal.coeRingHom hzi⟩

/-- For finite `z : ℂ*` and `c : ℂ`, `stdPart z = c` iff `z` is infinitely close to `c`. -/
theorem stdPart_eq_iff_infinitelyClose {z : ℂ*} (hz : IsFinite z) {c : ℂ} :
    stdPart z = c ↔ InfinitelyClose z (c : ℂ*) := by
  refine ⟨fun h ↦ h ▸ infinitelyClose_stdPart hz, fun hc ↦ ?_⟩
  have hdiff := infinitelyClose_trans (infinitelyClose_symm (infinitelyClose_stdPart hz)) hc
  by_contra hne
  rw [infinitelyClose_def, ← ofComplex_sub] at hdiff
  exact not_isInfinitesimal_ofComplex_ne_zero (sub_ne_zero.mpr hne) hdiff

/-- For finite `z : ℂ*`, `‖stdPart z‖` equals the real standard part of `z.abs`. -/
theorem norm_stdPart {z : ℂ*} (hz : IsFinite z) :
    ‖stdPart z‖ = ArchimedeanClass.stdPart z.abs := by
  refine (sq_eq_sq₀ (norm_nonneg _) (ArchimedeanClass.stdPart_nonneg (abs_nonneg z))).mp ?_
  obtain ⟨hzr, hzi⟩ := isFinite_iff_re_im.mp hz
  calc ‖stdPart z‖ ^ 2 = Complex.normSq (stdPart z) := Complex.sq_norm _
    _ = ArchimedeanClass.stdPart (z.re * z.re) + ArchimedeanClass.stdPart (z.im * z.im) := by
      rw [Complex.normSq_apply, stdPart_re, stdPart_im, ArchimedeanClass.stdPart_mul hzr hzr,
        ArchimedeanClass.stdPart_mul hzi hzi]
    _ = ArchimedeanClass.stdPart (z.re ^ 2 + z.im ^ 2) := by
      rw [← pow_two, ← pow_two, ← ArchimedeanClass.stdPart_add
        (by rw [ArchimedeanClass.mk_pow]; exact nsmul_nonneg hzr 2)
        (by rw [ArchimedeanClass.mk_pow]; exact nsmul_nonneg hzi 2)]
    _ = ArchimedeanClass.stdPart (z.abs * z.abs) := by
      rw [← pow_two, ← normSq_def, normSq_eq_abs_sq]
    _ = ArchimedeanClass.stdPart z.abs ^ 2 := by rw [ArchimedeanClass.stdPart_mul hz hz, ← pow_two]

private theorem hyperreal_tendsto_stdPart_of_mk_nonneg {x : ℝ*} (hx : 0 ≤ ArchimedeanClass.mk x) :
    x.Tendsto (𝓝 (ArchimedeanClass.stdPart x)) :=
  Hyperreal.tendsto_iff_forall.mpr
    ⟨fun _ hs ↦ (ArchimedeanClass.lt_of_lt_stdPart Hyperreal.coeRingHom hx hs).le,
     fun _ hs ↦ (ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hx hs).le⟩

/-- If `ofSeq f` is finite, then `f` converges along `hyperfilter ℕ` to `stdPart (ofSeq f)`. -/
theorem tendsto_ofSeq_of_isFinite {f : ℕ → ℂ} (hf : IsFinite (ofSeq f)) :
    Filter.Tendsto f (hyperfilter ℕ) (𝓝 (stdPart (ofSeq f))) := by
  obtain ⟨hre, him⟩ := isFinite_iff_re_im.mp hf
  have hmap := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
    ((Hyperreal.tendsto_ofSeq.mp (hyperreal_tendsto_stdPart_of_mk_nonneg hre)).prodMk_nhds
      (Hyperreal.tendsto_ofSeq.mp (hyperreal_tendsto_stdPart_of_mk_nonneg him)))
  have hfun : (Complex.equivRealProdCLM.symm ∘ fun n ↦ ((f n).re, (f n).im)) = f := by
    ext1 n; apply Complex.ext <;> simp
  rw [hfun] at hmap
  convert hmap using 2
  apply Complex.ext <;> simp

/-- If `f` converges along `hyperfilter ℕ` to `c`, then `stdPart (ofSeq f) = c`. -/
theorem stdPart_ofSeq_of_tendsto {f : ℕ → ℂ} {c : ℂ}
    (hf : Filter.Tendsto f (hyperfilter ℕ) (𝓝 c)) : stdPart (ofSeq f) = c := by
  apply Complex.ext
  · exact Hyperreal.stdPart_of_tendsto (Hyperreal.tendsto_ofSeq.mpr
      (Complex.continuous_re.continuousAt.tendsto.comp hf))
  · exact Hyperreal.stdPart_of_tendsto (Hyperreal.tendsto_ofSeq.mpr
      (Complex.continuous_im.continuousAt.tendsto.comp hf))

/-- `ofSeq f` is finite iff `f` converges to some `c : ℂ` along `hyperfilter ℕ`. -/
theorem isFinite_ofSeq_iff_tendsto (f : ℕ → ℂ) :
    IsFinite (ofSeq f) ↔ ∃ c : ℂ, Filter.Tendsto f (hyperfilter ℕ) (𝓝 c) :=
  ⟨fun hf ↦ ⟨stdPart (ofSeq f), tendsto_ofSeq_of_isFinite hf⟩, fun ⟨_, hf⟩ ↦
    isFinite_iff_re_im.mpr
      ⟨Hyperreal.archimedeanClassMk_nonneg_of_tendsto
        (Hyperreal.tendsto_ofSeq.mpr (Complex.continuous_re.continuousAt.tendsto.comp hf)),
       Hyperreal.archimedeanClassMk_nonneg_of_tendsto
        (Hyperreal.tendsto_ofSeq.mpr (Complex.continuous_im.continuousAt.tendsto.comp hf))⟩⟩

/-- The subring of finite (limited) hypercomplex numbers in `ℂ*`. -/
def finiteSubring : Subring ℂ* where
  carrier := {z : ℂ* | IsFinite z}
  mul_mem' hz hw := hz.mul hw
  one_mem' := isFinite_one
  add_mem' hz hw := hz.add hw
  zero_mem' := isFinite_zero
  neg_mem' hz := hz.neg

@[simp, grind =] theorem mem_finiteSubring_iff {z : ℂ*} : z ∈ finiteSubring ↔ IsFinite z := Iff.rfl

/-- Every standard complex number lies in `finiteSubring`. -/
theorem ofComplex_mem_finiteSubring (c : ℂ) : (c : ℂ*) ∈ finiteSubring := isFinite_ofComplex c
/-- `finiteSubring` is closed under conjugation (`star`). -/
theorem star_mem_finiteSubring {z : ℂ*} (hz : z ∈ finiteSubring) : star z ∈ finiteSubring := hz.star

/-- Standard part restricted to `finiteSubring` as a surjective ring hom `finiteSubring →+* ℂ`. -/
def finiteSubringStdPartHom : finiteSubring →+* ℂ where
  toFun z := stdPart z.val
  map_one' := stdPart_one
  map_mul' z w := stdPart_mul z.property w.property
  map_zero' := stdPart_zero
  map_add' z w := stdPart_add z.property w.property

@[simp, grind =] theorem coe_finiteSubringStdPartHom (z : finiteSubring) :
    finiteSubringStdPartHom z = stdPart z.val := rfl
/-- `finiteSubringStdPartHom` commutes with conjugation (`star`). -/
theorem finiteSubringStdPartHom_star (z : finiteSubring) :
    finiteSubringStdPartHom ⟨star z.val, star_mem_finiteSubring z.property⟩ =
      star (finiteSubringStdPartHom z) := stdPart_star z.val
/-- `finiteSubringStdPartHom : finiteSubring →+* ℂ` is surjective. -/
theorem finiteSubringStdPartHom_surjective : Function.Surjective finiteSubringStdPartHom :=
  fun c ↦ ⟨⟨c, isFinite_ofComplex c⟩, stdPart_ofComplex c⟩

/-- The ideal of infinitesimal hypercomplex numbers inside `finiteSubring`. -/
def infinitesimalIdeal : Ideal finiteSubring where
  carrier := {z : finiteSubring | IsInfinitesimal z.val}
  add_mem' hx hy := hx.add hy
  zero_mem' := isInfinitesimal_zero
  smul_mem' r _ hx := r.property.mul_of_isInfinitesimal hx

@[simp, grind =] theorem mem_infinitesimalIdeal_iff {z : finiteSubring} :
    z ∈ infinitesimalIdeal ↔ IsInfinitesimal z.val := Iff.rfl

/-- The kernel of `finiteSubringStdPartHom` is `infinitesimalIdeal`. -/
theorem ker_finiteSubringStdPartHom : RingHom.ker finiteSubringStdPartHom = infinitesimalIdeal := by
  ext z
  rw [RingHom.mem_ker, coe_finiteSubringStdPartHom, mem_infinitesimalIdeal_iff,
    isInfinitesimal_iff_stdPart_eq_zero z.property]

/-- Canonical residue field isomorphism `finiteSubring ⧸ infinitesimalIdeal ≃+* ℂ`. -/
def finiteSubringQuotientEquiv : (finiteSubring ⧸ infinitesimalIdeal) ≃+* ℂ :=
  (Ideal.quotEquivOfEq ker_finiteSubringStdPartHom.symm).trans
    (RingHom.quotientKerEquivOfRightInverse (g := fun c : ℂ ↦ ⟨c, isFinite_ofComplex c⟩)
      fun c ↦ stdPart_ofComplex c)

@[simp, grind =] theorem finiteSubringQuotientEquiv_mk (z : finiteSubring) :
    finiteSubringQuotientEquiv (Ideal.Quotient.mk infinitesimalIdeal z) = stdPart z.val := rfl

/-! ### Fundamental Theorem of Algebra, Relative Algebraic Closedness, and Witnesses -/

/-- Every polynomial of positive degree over `ℂ*` has a root in `ℂ*`. -/
theorem exists_root_of_natDegree_pos (p : ℂ*[X]) (hp : 0 < p.natDegree) :
    ∃ z : ℂ*, p.IsRoot z :=
  IsAlgClosed.exists_root p (ne_of_gt (natDegree_pos_iff_degree_pos.mp hp))

open scoped TauCeti.RealClosure in
/-- The standard complex field `ℂ` is relatively algebraically closed in `ℂ*`: any root in `ℂ*`
of a nonzero polynomial `p : ℂ[X]` belongs to the image of `ℂ →+* ℂ*`. -/
theorem mem_range_ofComplex_of_eval₂_eq_zero {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ*}
    (hz : p.eval₂ ofComplexHom z = 0) : ∃ c : ℂ, z = (c : ℂ*) ∧ p.IsRoot c := by
  have hspl : p.Splits := by
    let e := QuadraticAlgebra.equivComplex.toRingEquiv
    have h1 : (p.map e.symm.toRingHom).Splits := IsAlgClosed.splits _
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id ℂ := by
      ext x; simp [e]
    simpa [Polynomial.map_map, hcomp] using h1.map e.toRingHom
  rw [Polynomial.eval₂_eq_eval_map] at hz
  have hmap_ne : p.map ofComplexHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff ofComplexHom_injective).mpr hp
  have hmem : z ∈ (p.map ofComplexHom).roots := (Polynomial.mem_roots hmap_ne).mpr hz
  have hroots : (p.map ofComplexHom).roots = p.roots.map ofComplexHom :=
    hspl.roots_map ofComplexHom
  rw [hroots, Multiset.mem_map] at hmem
  rcases hmem with ⟨c, hc, rfl⟩
  exact ⟨c, rfl, (Polynomial.mem_roots hp).mp hc⟩

private theorem eval_factor_inv (p : ℂ*[X]) {z : ℂ*} (hz : z ≠ 0) :
    p.eval z = z ^ p.natDegree * (p.leadingCoeff +
      ∑ i ∈ Finset.range p.natDegree, p.coeff i * z⁻¹ ^ (p.natDegree - i)) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← Polynomial.leadingCoeff,
    mul_add, Finset.mul_sum, add_comm, mul_comm (z ^ p.natDegree) p.leadingCoeff]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ p.natDegree := (Finset.mem_range.mp hi).le
  calc p.coeff i * z ^ i
      = p.coeff i * z ^ i * (z ^ (p.natDegree - i) * z⁻¹ ^ (p.natDegree - i)) := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    _ = z ^ p.natDegree * (p.coeff i * z⁻¹ ^ (p.natDegree - i)) := by
        rw [mul_assoc (p.coeff i), ← mul_assoc (z ^ i), ← pow_add, Nat.add_sub_of_le hi_le]; ring

/-- Every standard complex polynomial of positive degree maps infinite hypercomplex elements to
infinite hypercomplex elements. -/
theorem isInfinite_eval₂_of_isInfinite {p : ℂ[X]} (hp : 0 < p.natDegree) {z : ℂ*}
    (hz : IsInfinite z) : IsInfinite (p.eval₂ ofComplexHom z) := by
  have hz0 : z ≠ 0 := hz.ne_zero
  have hzinv : IsInfinitesimal z⁻¹ := (isInfinitesimal_inv_iff_isInfinite hz0).mpr hz
  have hq_deg : (p.map ofComplexHom).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ofComplexHom_injective p
  have hsum_inf : IsInfinitesimal (∑ i ∈ Finset.range (p.map ofComplexHom).natDegree,
      (p.map ofComplexHom).coeff i * z⁻¹ ^ ((p.map ofComplexHom).natDegree - i)) := by
    refine Finset.sum_induction _ (fun u ↦ IsInfinitesimal u) (fun _ _ ha hb ↦ ha.add hb)
      isInfinitesimal_zero fun i hi ↦ ?_
    rw [Polynomial.coeff_map]
    exact (isFinite_ofComplex (p.coeff i)).mul_of_isInfinitesimal
      (hzinv.pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)))
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hlead_eq : (p.map ofComplexHom).leadingCoeff = (p.leadingCoeff : ℂ*) := by
    rw [Polynomial.leadingCoeff_map_of_injective ofComplexHom_injective, coe_ofComplexHom]
  have hfactor_not_inf : ¬IsInfinitesimal ((p.map ofComplexHom).leadingCoeff +
      ∑ i ∈ Finset.range (p.map ofComplexHom).natDegree,
        (p.map ofComplexHom).coeff i * z⁻¹ ^ ((p.map ofComplexHom).natDegree - i)) := by
    intro hinf
    rw [hlead_eq] at hinf
    exact not_isInfinitesimal_ofComplex_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (by simpa using hinf.sub hsum_inf)
  rw [Polynomial.eval₂_eq_eval_map, eval_factor_inv _ hz0, hq_deg]
  exact (hz.pow hp.ne').mul_of_not_isInfinitesimal (by simpa [hq_deg] using hfactor_not_inf)

/-- Coefficientwise standard-part polynomial `∑ i ∈ p.support, stdPart (p.coeff i) * X ^ i`. -/
def stdPartPoly (p : ℂ*[X]) : ℂ[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (stdPart (p.coeff i))

@[simp]
theorem coeff_stdPartPoly (p : ℂ*[X]) (i : ℕ) : (stdPartPoly p).coeff i = stdPart (p.coeff i) := by
  simp only [stdPartPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff] at h
    rw [h, stdPart_zero]

/-- Standard part commutes with evaluating finite-coefficient polynomials at finite points. -/
theorem stdPart_eval {p : ℂ*[X]} (hfin : ∀ i, IsFinite (p.coeff i)) {z : ℂ*} (hz : IsFinite z) :
    stdPart (p.eval z) = (stdPartPoly p).eval (stdPart z) := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    stdPart_sum _ _ fun i _ ↦ (hfin i).mul (hz.pow i)]
  have hsub : (stdPartPoly p).support ⊆ p.support := fun i hi ↦ by
    rw [Polynomial.mem_support_iff, coeff_stdPartPoly] at hi
    rw [Polynomial.mem_support_iff]
    exact fun h0 ↦ hi (by rw [h0, stdPart_zero])
  symm
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_stdPartPoly, stdPart_mul (hfin i) (hz.pow i), stdPart_pow hz i]
  · intro i _ hnot
    rw [Polynomial.notMem_support_iff] at hnot
    simp [hnot]

/-- Any root in `ℂ*` of a polynomial with finite coefficients and non-infinitesimal leading
coefficient is finite, and its standard part is a root of `stdPartPoly p`. -/
theorem isFinite_of_isRoot_of_isFinite (p : ℂ*[X]) (hfin : ∀ i, IsFinite (p.coeff i))
    (hlead : ¬IsInfinitesimal p.leadingCoeff) {z : ℂ*} (hz : p.IsRoot z) :
    IsFinite z ∧ (stdPartPoly p).IsRoot (stdPart z) := by
  have hzfin : IsFinite z := by
    by_contra hnot
    have hzinf : IsInfinite z := isInfinite_iff_not_isFinite.mpr hnot
    have hz0 : z ≠ 0 := hzinf.ne_zero
    have hd_pos : 0 < p.natDegree := by
      by_contra hd0
      have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hd0)
      rw [Polynomial.IsRoot, hp_eq, Polynomial.eval_C] at hz
      rw [hp_eq, Polynomial.leadingCoeff_C] at hlead
      exact hlead (hz ▸ isInfinitesimal_zero)
    have hzinv : IsInfinitesimal z⁻¹ := (isInfinitesimal_inv_iff_isInfinite hz0).mpr hzinf
    have hsum_inf :
        IsInfinitesimal (∑ i ∈ Finset.range p.natDegree, p.coeff i * z⁻¹ ^ (p.natDegree - i)) := by
      refine Finset.sum_induction _ (fun u ↦ IsInfinitesimal u) (fun _ _ ha hb ↦ ha.add hb)
        isInfinitesimal_zero fun i hi ↦ ?_
      exact (hfin i).mul_of_isInfinitesimal
        (hzinv.pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)))
    have hfact := eval_factor_inv p hz0
    rw [hz.eq_zero, eq_comm, mul_eq_zero] at hfact
    have hsum_zero := hfact.resolve_left (pow_ne_zero p.natDegree hz0)
    exact hlead ((eq_neg_of_add_eq_zero_left hsum_zero) ▸ hsum_inf.neg)
  exact ⟨hzfin, by rw [Polynomial.IsRoot, ← stdPart_eval hfin hzfin, hz.eq_zero, stdPart_zero]⟩

/-! ### Nonstandard Separating and Sharpness Witnesses -/

/-- The canonical infinite positive hyperreal `ω` viewed in `ℂ*` is infinite. -/
theorem omega_hypercomplex_isInfinite : IsInfinite (ω : ℂ*) := by
  rw [isInfinite_ofHyperreal]; exact Hyperreal.archimedeanClassMk_omega_neg

/-- The canonical infinitesimal hyperreal `ε` viewed in `ℂ*` is nonzero and infinitesimal. -/
theorem epsilon_hypercomplex_isInfinitesimal : IsInfinitesimal (ε : ℂ*) ∧ (ε : ℂ*) ≠ 0 :=
  ⟨by rw [isInfinitesimal_ofHyperreal]; exact Hyperreal.archimedeanClassMk_epsilon_pos,
   ofHyperreal_ne.mpr Hyperreal.epsilon_ne_zero⟩

/-- `1 + ε * I` is finite with standard part `1`. -/
theorem one_add_epsilon_mul_I_finite :
    IsFinite (1 + (ε : ℂ*) * I) ∧ stdPart (1 + (ε : ℂ*) * I) = 1 := by
  have hε : IsFinite (ε : ℂ*) := epsilon_hypercomplex_isInfinitesimal.1.isFinite
  refine ⟨isFinite_one.add (hε.mul isFinite_I), ?_⟩
  rw [stdPart_add isFinite_one (hε.mul isFinite_I), stdPart_one, stdPart_mul hε isFinite_I,
    stdPart_eq_zero_of_isInfinitesimal epsilon_hypercomplex_isInfinitesimal.1, zero_mul, add_zero]

/-- `ω * I` is infinite and not finite. -/
theorem omega_mul_I_not_finite : IsInfinite ((ω : ℂ*) * I) ∧ ¬IsFinite ((ω : ℂ*) * I) := by
  have hinf : IsInfinite ((ω : ℂ*) * I) :=
    omega_hypercomplex_isInfinite.mul_of_not_isInfinitesimal
      (fun h ↦ not_isInfinitesimal_ofComplex_ne_zero Complex.I_ne_zero (by simpa using h))
  exact ⟨hinf, fun hfin ↦ (isFinite_iff_not_isInfinite.mp hfin) hinf⟩

/-- The canonical embedding `ofComplex : ℂ → ℂ*` is not surjective (`ℂ*` properly extends `ℂ`).
-/
theorem not_surjective_ofComplex : ¬Function.Surjective ofComplex := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (ω : ℂ*)
  exact not_le_of_gt omega_hypercomplex_isInfinite (hc ▸ isFinite_ofComplex c)

/-- The nonstandard quadratic `X ^ 2 - (ω : ℂ*)` has an infinite root `sqrt (ω : ℂ*)` in `ℂ*`.
-/
theorem exists_infinite_root_sq_sub_omega :
    ∃ z : ℂ*, (X ^ 2 - C (ω : ℂ*)).IsRoot z ∧ IsInfinite z := by
  refine ⟨sqrt (ω : ℂ*), by simp [Polynomial.IsRoot], ?_⟩
  rw [sqrt_ofHyperreal_nonneg Hyperreal.omega_pos.le, isInfinite_ofHyperreal]
  have hsq : 2 • ArchimedeanClass.mk (TauCeti.RealClosure.nonnegSqrt Hyperreal.omega_pos.le) =
      ArchimedeanClass.mk ω := by
    rw [← ArchimedeanClass.mk_pow, TauCeti.RealClosure.sq_nonnegSqrt Hyperreal.omega_pos.le]
  by_contra hle
  exact (nsmul_nonneg (not_lt.mp hle) 2).not_gt (hsq ▸ Hyperreal.archimedeanClassMk_omega_neg)

/-- The nonstandard quadratic `X ^ 2 + (ε : ℂ*)` has a nonzero infinitesimal root in `ℂ*`. -/
theorem exists_nonzero_infinitesimal_root_sq_add_epsilon :
    ∃ z : ℂ*, (X ^ 2 + C (ε : ℂ*)).IsRoot z ∧ IsInfinitesimal z ∧ z ≠ 0 := by
  refine ⟨sqrt (-(ε : ℂ*)), by simp [Polynomial.IsRoot], ?_, ?_⟩
  · rw [← ofHyperreal_neg, sqrt_ofHyperreal_nonpos (neg_nonpos.mpr Hyperreal.epsilon_pos.le),
      isInfinitesimal_def, abs_mul, abs_I, mul_one, abs_ofHyperreal,
      _root_.abs_of_nonneg (TauCeti.RealClosure.nonnegSqrt_nonneg _)]
    have hsq : 2 • ArchimedeanClass.mk (TauCeti.RealClosure.nonnegSqrt
        (neg_nonneg.mpr (neg_nonpos.mpr Hyperreal.epsilon_pos.le))) = ArchimedeanClass.mk ε := by
      rw [← ArchimedeanClass.mk_pow, TauCeti.RealClosure.sq_nonnegSqrt, neg_neg]
    by_contra hle
    exact (hsq ▸ nsmul_nonpos (not_lt.mp hle) 2).not_gt Hyperreal.archimedeanClassMk_epsilon_pos
  · intro h0
    have hsq := sq_sqrt (-(ε : ℂ*))
    rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero, ofHyperreal_eq_zero] at hsq
    exact Hyperreal.epsilon_ne_zero hsq

/-- Sharpness witness for `isFinite_of_isRoot_of_isFinite`: `(ε : ℂ*) * X - 1` has finite
coefficients, yet its unique root `(ω : ℂ*)` is infinite because `(ε : ℂ*)` is infinitesimal. -/
theorem epsilon_mul_X_sub_one_infinite_root :
    (∀ i, IsFinite ((C (ε : ℂ*) * X - 1 : ℂ*[X]).coeff i)) ∧
      ((C (ε : ℂ*) * X - 1 : ℂ*[X]).IsRoot (ω : ℂ*)) ∧
      IsInfinite (ω : ℂ*) := by
  refine ⟨fun i ↦ ?_, ?_, omega_hypercomplex_isInfinite⟩
  · rcases i with _ | _ | i
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, AddMonoidAlgebra.coeff_one_zero]
      exact (isFinite_zero.sub isFinite_one)
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      simpa using epsilon_hypercomplex_isInfinitesimal.1.isFinite
    · simp [Polynomial.coeff_one]
  · simp [Polynomial.IsRoot, ← ofHyperreal_mul]

/-- Sharpness witness for `norm_stdPart`: `1 + (ω : ℂ*) * I` is not finite and violates
`‖stdPart z‖ = ArchimedeanClass.stdPart z.abs`. -/
theorem one_add_omega_mul_I_norm_stdPart_ne :
    ¬IsFinite (1 + (ω : ℂ*) * I) ∧
      ‖stdPart (1 + (ω : ℂ*) * I)‖ ≠ ArchimedeanClass.stdPart (1 + (ω : ℂ*) * I).abs := by
  have hnotfin : ¬IsFinite (1 + (ω : ℂ*) * I) := by
    rw [isFinite_iff_re_im, re_add, im_add, re_one, im_one, re_mul, im_mul, re_ofHyperreal,
      im_ofHyperreal, re_I, im_I]
    simp [Hyperreal.archimedeanClassMk_omega_neg.not_ge]
  have hnorm : ‖stdPart (1 + (ω : ℂ*) * I)‖ = 1 := by
    have hstd : stdPart (1 + (ω : ℂ*) * I) = 1 := by
      apply Complex.ext <;> simp [Hyperreal.stdPart_omega]
    simp [hstd]
  have hmk_abs : ArchimedeanClass.mk (1 + (ω : ℂ*) * I).abs < 0 :=
    isInfinite_iff_not_isFinite.mpr hnotfin
  have hstd_abs : ArchimedeanClass.stdPart (1 + (ω : ℂ*) * I).abs = 0 :=
    ArchimedeanClass.stdPart_eq_zero.mpr hmk_abs.ne
  rw [hnorm, hstd_abs]
  exact ⟨hnotfin, one_ne_zero⟩

end Hypercomplex
end
