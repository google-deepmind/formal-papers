module

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DualNumber

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hybrid Numbers over a Commutative Ring

This module develops Özdemir's four-dimensional non-commutative associative algebra of **hybrid
numbers** `QuaternionAlgebra.HybridNumber R` over an arbitrary commutative ring `R`, generated
over `R` by the three hypercomplex units `I`, `eps`, and `H` subject to the multiplication rules
$$i^2 = -1, \qquad \varepsilon^2 = 0, \qquad h^2 = 1, \qquad i h = -h i = i + \varepsilon.$$

The algebra $\mathbb{K}(R)$ simultaneously generalizes complex, dual, and hyperbolic
(split-complex) numbers via canonical injective $R$-algebra embeddings from
`QuadraticAlgebra R (-1) 0`, `DualNumber R`, and `SplitComplex R`, carries a canonical involution
`star` (`StarRing`), an indefinite quadratic norm `normSq` satisfying $z \bar{z} = \bar{z} z =
\mathrm{normSq}(z)$, symmetric scalar and skew-symmetric vector products, and a canonical
$2 \times 2$ matrix representation `toMatrix : HybridNumber R →ₐ[R] Matrix (Fin 2) (Fin 2) R`
which becomes an $R$-algebra isomorphism `toMatrixAlgEquiv` whenever `2` is invertible in `R`.

## Main declarations

* `QuaternionAlgebra.HybridNumber`: structure with coordinates `re`, `imI`, `imEps`, `imH` over `R`.
* `QuaternionAlgebra.HybridNumber.instRing`, `QuaternionAlgebra.HybridNumber.instAlgebra`,
  `QuaternionAlgebra.HybridNumber.instStarRing`: associative `R`-algebra and `StarRing` structures
  over any commutative ring `R`.
* `QuaternionAlgebra.HybridNumber.I`, `QuaternionAlgebra.HybridNumber.eps`,
  `QuaternionAlgebra.HybridNumber.H`: canonical hypercomplex basis units and their multiplication
  laws (`I_mul_I`, `eps_mul_eps`, `H_mul_H`, `I_mul_H`, `H_mul_I`, `I_mul_eps`, `eps_mul_I`,
  `eps_mul_H`, `H_mul_eps`).
* `QuaternionAlgebra.HybridNumber.normSq`, `QuaternionAlgebra.HybridNumber.self_mul_star`,
  `QuaternionAlgebra.HybridNumber.star_mul_self`, `QuaternionAlgebra.HybridNumber.normSq_mul`:
  indefinite quadratic norm $a^2 + b^2 - 2bc - d^2$ and multiplicativity.
* `QuaternionAlgebra.HybridNumber.scalarProd`, `QuaternionAlgebra.HybridNumber.vecProd`: polar
  symmetric scalar product and skew-symmetric vector product.
* `QuaternionAlgebra.HybridNumber.ofComplex`, `QuaternionAlgebra.HybridNumber.ofDual`,
  `QuaternionAlgebra.HybridNumber.ofSplitComplex`: canonical `R`-algebra embeddings of complex,
  dual, and split-complex numbers.
* `QuaternionAlgebra.HybridNumber.toMatrix`, `QuaternionAlgebra.HybridNumber.toMatrixAlgEquiv`,
  `QuaternionAlgebra.HybridNumber.det_toMatrix`, `QuaternionAlgebra.HybridNumber.trace_toMatrix`:
  canonical $2 \times 2$ matrix representation and splitting isomorphism when `2` is invertible.

## References

* Selime Beyza Özçevik, Abdullah Dertli, Savaş Karaahmetoğlu, *Fibonacci-Lucas Spinors Obtained
  from Hybrid Numbers*, arXiv:2406.15393 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuaternionAlgebra

/-- A hybrid number $a + b i + c \varepsilon + d h$ with coordinates in `R`, where
$i^2 = -1$, $\varepsilon^2 = 0$, $h^2 = 1$, and $i h = -h i = i + \varepsilon$. -/
@[ext]
structure HybridNumber (R : Type*) where
  /-- The real (scalar) coordinate. -/
  re : R
  /-- The complex imaginary ($i$) coordinate. -/
  imI : R
  /-- The dual ($\varepsilon$) coordinate. -/
  imEps : R
  /-- The hyperbolic ($h$) coordinate. -/
  imH : R

namespace HybridNumber

section BasicOps

variable {R : Type*}

instance [Zero R] : Zero (HybridNumber R) where
  zero := ⟨0, 0, 0, 0⟩

@[simp] theorem zero_re [Zero R] : (0 : HybridNumber R).re = 0 := rfl

@[simp] theorem zero_imI [Zero R] : (0 : HybridNumber R).imI = 0 := rfl

@[simp] theorem zero_imEps [Zero R] : (0 : HybridNumber R).imEps = 0 := rfl

@[simp] theorem zero_imH [Zero R] : (0 : HybridNumber R).imH = 0 := rfl

instance [Zero R] [One R] : One (HybridNumber R) where
  one := ⟨1, 0, 0, 0⟩

@[simp] theorem one_re [Zero R] [One R] : (1 : HybridNumber R).re = 1 := rfl

@[simp] theorem one_imI [Zero R] [One R] : (1 : HybridNumber R).imI = 0 := rfl

@[simp] theorem one_imEps [Zero R] [One R] : (1 : HybridNumber R).imEps = 0 := rfl

@[simp] theorem one_imH [Zero R] [One R] : (1 : HybridNumber R).imH = 0 := rfl

instance [Add R] : Add (HybridNumber R) where
  add z w := ⟨z.re + w.re, z.imI + w.imI, z.imEps + w.imEps, z.imH + w.imH⟩

@[simp] theorem add_re [Add R] (z w : HybridNumber R) : (z + w).re = z.re + w.re := rfl

@[simp] theorem add_imI [Add R] (z w : HybridNumber R) : (z + w).imI = z.imI + w.imI := rfl

@[simp] theorem add_imEps [Add R] (z w : HybridNumber R) :
    (z + w).imEps = z.imEps + w.imEps := rfl

@[simp] theorem add_imH [Add R] (z w : HybridNumber R) : (z + w).imH = z.imH + w.imH := rfl

instance [Neg R] : Neg (HybridNumber R) where
  neg z := ⟨-z.re, -z.imI, -z.imEps, -z.imH⟩

@[simp] theorem neg_re [Neg R] (z : HybridNumber R) : (-z).re = -z.re := rfl

@[simp] theorem neg_imI [Neg R] (z : HybridNumber R) : (-z).imI = -z.imI := rfl

@[simp] theorem neg_imEps [Neg R] (z : HybridNumber R) : (-z).imEps = -z.imEps := rfl

@[simp] theorem neg_imH [Neg R] (z : HybridNumber R) : (-z).imH = -z.imH := rfl

instance [Sub R] : Sub (HybridNumber R) where
  sub z w := ⟨z.re - w.re, z.imI - w.imI, z.imEps - w.imEps, z.imH - w.imH⟩

@[simp] theorem sub_re [Sub R] (z w : HybridNumber R) : (z - w).re = z.re - w.re := rfl

@[simp] theorem sub_imI [Sub R] (z w : HybridNumber R) : (z - w).imI = z.imI - w.imI := rfl

@[simp] theorem sub_imEps [Sub R] (z w : HybridNumber R) :
    (z - w).imEps = z.imEps - w.imEps := rfl

@[simp] theorem sub_imH [Sub R] (z w : HybridNumber R) : (z - w).imH = z.imH - w.imH := rfl

instance [Neg R] : Star (HybridNumber R) where
  star z := ⟨z.re, -z.imI, -z.imEps, -z.imH⟩

@[simp] theorem star_re [Neg R] (z : HybridNumber R) : (star z).re = z.re := rfl

@[simp] theorem star_imI [Neg R] (z : HybridNumber R) : (star z).imI = -z.imI := rfl

@[simp] theorem star_imEps [Neg R] (z : HybridNumber R) :
    (star z).imEps = -z.imEps := rfl

@[simp] theorem star_imH [Neg R] (z : HybridNumber R) : (star z).imH = -z.imH := rfl

instance [SMul R R] : SMul R (HybridNumber R) where
  smul r z := ⟨r • z.re, r • z.imI, r • z.imEps, r • z.imH⟩

@[simp] theorem smul_re [SMul R R] (r : R) (z : HybridNumber R) : (r • z).re = r • z.re := rfl

@[simp] theorem smul_imI [SMul R R] (r : R) (z : HybridNumber R) :
    (r • z).imI = r • z.imI := rfl

@[simp] theorem smul_imEps [SMul R R] (r : R) (z : HybridNumber R) :
    (r • z).imEps = r • z.imEps := rfl

@[simp] theorem smul_imH [SMul R R] (r : R) (z : HybridNumber R) :
    (r • z).imH = r • z.imH := rfl

instance [NatCast R] [Zero R] : NatCast (HybridNumber R) where
  natCast n := ⟨n, 0, 0, 0⟩

@[simp] theorem natCast_re [NatCast R] [Zero R] (n : ℕ) : (n : HybridNumber R).re = n := rfl

@[simp] theorem natCast_imI [NatCast R] [Zero R] (n : ℕ) : (n : HybridNumber R).imI = 0 := rfl

@[simp] theorem natCast_imEps [NatCast R] [Zero R] (n : ℕ) :
    (n : HybridNumber R).imEps = 0 := rfl

@[simp] theorem natCast_imH [NatCast R] [Zero R] (n : ℕ) : (n : HybridNumber R).imH = 0 := rfl

instance [IntCast R] [Zero R] : IntCast (HybridNumber R) where
  intCast n := ⟨n, 0, 0, 0⟩

@[simp] theorem intCast_re [IntCast R] [Zero R] (n : ℤ) : (n : HybridNumber R).re = n := rfl

@[simp] theorem intCast_imI [IntCast R] [Zero R] (n : ℤ) : (n : HybridNumber R).imI = 0 := rfl

@[simp] theorem intCast_imEps [IntCast R] [Zero R] (n : ℤ) :
    (n : HybridNumber R).imEps = 0 := rfl

@[simp] theorem intCast_imH [IntCast R] [Zero R] (n : ℤ) : (n : HybridNumber R).imH = 0 := rfl

instance [Add R] [Sub R] [Mul R] : Mul (HybridNumber R) where
  mul z w :=
    { re := z.re * w.re - z.imI * w.imI + z.imI * w.imEps + z.imEps * w.imI + z.imH * w.imH
      imI := z.re * w.imI + z.imI * w.re + z.imI * w.imH - z.imH * w.imI
      imEps := z.re * w.imEps + z.imEps * w.re + z.imI * w.imH - z.imEps * w.imH -
        z.imH * w.imI + z.imH * w.imEps
      imH := z.re * w.imH + z.imH * w.re - z.imI * w.imEps + z.imEps * w.imI }

@[simp] theorem mul_re [Add R] [Sub R] [Mul R] (z w : HybridNumber R) :
    (z * w).re =
      z.re * w.re - z.imI * w.imI + z.imI * w.imEps + z.imEps * w.imI + z.imH * w.imH := rfl

@[simp] theorem mul_imI [Add R] [Sub R] [Mul R] (z w : HybridNumber R) :
    (z * w).imI = z.re * w.imI + z.imI * w.re + z.imI * w.imH - z.imH * w.imI := rfl

@[simp] theorem mul_imEps [Add R] [Sub R] [Mul R] (z w : HybridNumber R) :
    (z * w).imEps = z.re * w.imEps + z.imEps * w.re + z.imI * w.imH - z.imEps * w.imH -
      z.imH * w.imI + z.imH * w.imEps := rfl

@[simp] theorem mul_imH [Add R] [Sub R] [Mul R] (z w : HybridNumber R) :
    (z * w).imH = z.re * w.imH + z.imH * w.re - z.imI * w.imEps + z.imEps * w.imI := rfl

/-- The complex imaginary unit $i = (0, 1, 0, 0)$ in `HybridNumber R`. -/
def I [Zero R] [One R] : HybridNumber R := ⟨0, 1, 0, 0⟩

/-- The dual unit $\varepsilon = (0, 0, 1, 0)$ in `HybridNumber R`. -/
def eps [Zero R] [One R] : HybridNumber R := ⟨0, 0, 1, 0⟩

/-- The hyperbolic unit $h = (0, 0, 0, 1)$ in `HybridNumber R`. -/
def H [Zero R] [One R] : HybridNumber R := ⟨0, 0, 0, 1⟩

@[simp] theorem I_re [Zero R] [One R] : (I : HybridNumber R).re = 0 := rfl

@[simp] theorem I_imI [Zero R] [One R] : (I : HybridNumber R).imI = 1 := rfl

@[simp] theorem I_imEps [Zero R] [One R] : (I : HybridNumber R).imEps = 0 := rfl

@[simp] theorem I_imH [Zero R] [One R] : (I : HybridNumber R).imH = 0 := rfl

@[simp] theorem eps_re [Zero R] [One R] : (eps : HybridNumber R).re = 0 := rfl

@[simp] theorem eps_imI [Zero R] [One R] : (eps : HybridNumber R).imI = 0 := rfl

@[simp] theorem eps_imEps [Zero R] [One R] : (eps : HybridNumber R).imEps = 1 := rfl

@[simp] theorem eps_imH [Zero R] [One R] : (eps : HybridNumber R).imH = 0 := rfl

@[simp] theorem H_re [Zero R] [One R] : (H : HybridNumber R).re = 0 := rfl

@[simp] theorem H_imI [Zero R] [One R] : (H : HybridNumber R).imI = 0 := rfl

@[simp] theorem H_imEps [Zero R] [One R] : (H : HybridNumber R).imEps = 0 := rfl

@[simp] theorem H_imH [Zero R] [One R] : (H : HybridNumber R).imH = 1 := rfl

end BasicOps

section CommRing

variable {R : Type*} [CommRing R]

instance instRing : Ring (HybridNumber R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instAlgebra : Algebra R (HybridNumber R) where
  algebraMap :=
    { toFun r := ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' r s := by ext <;> simp
      map_zero' := rfl
      map_add' r s := by ext <;> simp }
  commutes' r z := by ext <;> simp <;> ring
  smul_def' r z := by ext <;> simp

instance instStarRing : StarRing (HybridNumber R) where
  star_involutive z := by ext <;> simp
  star_mul z w := by ext <;> simp <;> ring
  star_add z w := by ext <;> simp <;> ring

@[simp] theorem algebraMap_re (r : R) : (algebraMap R (HybridNumber R) r).re = r := rfl

@[simp] theorem algebraMap_imI (r : R) : (algebraMap R (HybridNumber R) r).imI = 0 := rfl

@[simp] theorem algebraMap_imEps (r : R) : (algebraMap R (HybridNumber R) r).imEps = 0 := rfl

@[simp] theorem algebraMap_imH (r : R) : (algebraMap R (HybridNumber R) r).imH = 0 := rfl

/-- Basis expansion $z = a + b i + c \varepsilon + d h$ in `HybridNumber R`. -/
theorem eq_re_add_imI_mul_I_add_imEps_mul_eps_add_imH_mul_H (z : HybridNumber R) :
    z = algebraMap R (HybridNumber R) z.re +
      z.imI • (I : HybridNumber R) +
      z.imEps • (eps : HybridNumber R) +
      z.imH • (H : HybridNumber R) := by
  ext <;> simp

/-! ### Multiplication table of the hypercomplex units -/

/-- $i^2 = -1$. -/
@[simp] theorem I_mul_I : (I : HybridNumber R) * I = -1 := by ext <;> simp

/-- $\varepsilon^2 = 0$. -/
@[simp] theorem eps_mul_eps : (eps : HybridNumber R) * eps = 0 := by ext <;> simp

/-- $h^2 = 1$. -/
@[simp] theorem H_mul_H : (H : HybridNumber R) * H = 1 := by ext <;> simp

/-- $i h = i + \varepsilon$. -/
@[simp] theorem I_mul_H : (I : HybridNumber R) * H = I + eps := by ext <;> simp

/-- $h i = -i - \varepsilon$. -/
@[simp] theorem H_mul_I : (H : HybridNumber R) * I = -I - eps := by ext <;> simp

/-- $i \varepsilon = 1 - h$. -/
@[simp] theorem I_mul_eps : (I : HybridNumber R) * eps = 1 - H := by ext <;> simp

/-- $\varepsilon i = 1 + h$. -/
@[simp] theorem eps_mul_I : (eps : HybridNumber R) * I = 1 + H := by ext <;> simp

/-- $\varepsilon h = -\varepsilon$. -/
@[simp] theorem eps_mul_H : (eps : HybridNumber R) * H = -eps := by ext <;> simp

/-- $h \varepsilon = \varepsilon$. -/
@[simp] theorem H_mul_eps : (H : HybridNumber R) * eps = eps := by ext <;> simp

/-! ### Indefinite quadratic norm, scalar product, and vector product -/

/-- The indefinite quadratic norm $N(a + b i + c \varepsilon + d h) = a^2 + b^2 - 2 b c - d^2$. -/
def normSq (z : HybridNumber R) : R :=
  z.re ^ 2 + z.imI ^ 2 - 2 * z.imI * z.imEps - z.imH ^ 2

/-- Unfolding equation for `HybridNumber.normSq`. -/
theorem normSq_def (z : HybridNumber R) :
    normSq z = z.re ^ 2 + z.imI ^ 2 - 2 * z.imI * z.imEps - z.imH ^ 2 := rfl

@[simp] theorem normSq_star (z : HybridNumber R) : normSq (star z) = normSq z := by
  simp only [normSq_def, star_re, star_imI, star_imEps, star_imH]
  ring

/-- $z \bar{z} = N(z)$ inside `HybridNumber R`. -/
theorem self_mul_star (z : HybridNumber R) :
    z * star z = algebraMap R (HybridNumber R) (normSq z) := by
  ext <;> simp only [normSq_def, mul_re, mul_imI, mul_imEps, mul_imH, star_re, star_imI,
    star_imEps, star_imH, algebraMap_re, algebraMap_imI, algebraMap_imEps, algebraMap_imH] <;> ring

/-- $\bar{z} z = N(z)$ inside `HybridNumber R`. -/
theorem star_mul_self (z : HybridNumber R) :
    star z * z = algebraMap R (HybridNumber R) (normSq z) := by
  ext <;> simp only [normSq_def, mul_re, mul_imI, mul_imEps, mul_imH, star_re, star_imI,
    star_imEps, star_imH, algebraMap_re, algebraMap_imI, algebraMap_imEps, algebraMap_imH] <;> ring

/-- Multiplicativity of the quadratic norm: $N(z w) = N(z) N(w)$. -/
theorem normSq_mul (z w : HybridNumber R) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq_def, mul_re, mul_imI, mul_imEps, mul_imH]
  ring

/-- Symmetric scalar product $g(z_1, z_2) = a_1 a_2 + b_1 b_2 - b_1 c_2 - b_2 c_1 - d_1 d_2$. -/
def scalarProd (z w : HybridNumber R) : R :=
  z.re * w.re + z.imI * w.imI - z.imI * w.imEps - w.imI * z.imEps - z.imH * w.imH

/-- Unfolding equation for `HybridNumber.scalarProd`. -/
theorem scalarProd_def (z w : HybridNumber R) :
    scalarProd z w =
      z.re * w.re + z.imI * w.imI - z.imI * w.imEps - w.imI * z.imEps - z.imH * w.imH := rfl

theorem scalarProd_comm (z w : HybridNumber R) : scalarProd z w = scalarProd w z := by
  simp only [scalarProd_def]
  ring

@[simp] theorem scalarProd_self (z : HybridNumber R) : scalarProd z z = normSq z := by
  simp only [scalarProd_def, normSq_def]
  ring

/-- Polar identity $2 g(z_1, z_2) = z_1 \overline{z_2} + z_2 \overline{z_1}$. -/
theorem two_smul_scalarProd (z w : HybridNumber R) :
    algebraMap R (HybridNumber R) ((2 : R) * scalarProd z w) = z * star w + w * star z := by
  ext <;> simp [scalarProd_def] <;> ring

/-- Skew-symmetric vector product $z_1 \times z_2$ satisfying
$2 (z_1 \times z_2) = z_1 \overline{z_2} - z_2 \overline{z_1}$. -/
def vecProd (z w : HybridNumber R) : HybridNumber R where
  re := 0
  imI := z.imI * w.re - z.re * w.imI + z.imH * w.imI - z.imI * w.imH
  imEps := z.imEps * w.re - z.re * w.imEps + z.imH * w.imI - z.imI * w.imH +
    z.imEps * w.imH - z.imH * w.imEps
  imH := z.imH * w.re - z.re * w.imH + z.imI * w.imEps - z.imEps * w.imI

/-- Characteristic identity $2 (z_1 \times z_2) = z_1 \overline{z_2} - z_2 \overline{z_1}$. -/
theorem two_smul_vecProd (z w : HybridNumber R) :
    (2 : R) • vecProd z w = z * star w - w * star z := by
  ext <;> simp [vecProd] <;> ring

/-! ### Canonical subalgebra embeddings and $2 \times 2$ matrix representation -/

/-- Canonical `R`-algebra embedding of complex numbers `QuadraticAlgebra R (-1) 0` into
`HybridNumber R`. -/
def ofComplex : QuadraticAlgebra R (-1) 0 →ₐ[R] HybridNumber R where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := rfl
  map_mul' z w := by ext <;> simp [sub_eq_add_neg]
  map_zero' := rfl
  map_add' z w := by ext <;> simp
  commutes' r := rfl

@[simp] theorem ofComplex_apply (z : QuadraticAlgebra R (-1) 0) :
    ofComplex z = ⟨z.re, z.im, 0, 0⟩ := rfl

/-- Canonical `R`-algebra embedding of `DualNumber R` into `HybridNumber R`. -/
def ofDual : DualNumber R →ₐ[R] HybridNumber R where
  toFun z := ⟨z.fst, 0, z.snd, 0⟩
  map_one' := rfl
  map_mul' z w := by ext <;> simp
  map_zero' := rfl
  map_add' z w := by ext <;> simp
  commutes' r := rfl

@[simp] theorem ofDual_apply (z : DualNumber R) :
    ofDual z = ⟨z.fst, 0, z.snd, 0⟩ := rfl

/-- Canonical `R`-algebra embedding of hyperbolic / split-complex numbers `SplitComplex R` into
`HybridNumber R`. -/
def ofSplitComplex : SplitComplex R →ₐ[R] HybridNumber R where
  toFun z := ⟨z.re, 0, 0, z.im⟩
  map_one' := rfl
  map_mul' z w := by ext <;> simp
  map_zero' := rfl
  map_add' z w := by ext <;> simp
  commutes' r := rfl

@[simp] theorem ofSplitComplex_apply (z : SplitComplex R) :
    ofSplitComplex z = ⟨z.re, 0, 0, z.im⟩ := rfl

/-- Canonical `R`-algebra representation `HybridNumber R →ₐ[R] Matrix (Fin 2) (Fin 2) R` sending
$a + b i + c \varepsilon + d h \mapsto \begin{pmatrix} a + c & b - c + d \\ -b + c + d & a - c
\end{pmatrix}$. -/
def toMatrix : HybridNumber R →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun z := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => z.re + z.imEps
    | 0, 1 => z.imI - z.imEps + z.imH
    | 1, 0 => -z.imI + z.imEps + z.imH
    | 1, 1 => z.re - z.imEps
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

@[simp] theorem toMatrix_zero_zero (z : HybridNumber R) : toMatrix z 0 0 = z.re + z.imEps := rfl

@[simp] theorem toMatrix_zero_one (z : HybridNumber R) :
    toMatrix z 0 1 = z.imI - z.imEps + z.imH := rfl

@[simp] theorem toMatrix_one_zero (z : HybridNumber R) :
    toMatrix z 1 0 = -z.imI + z.imEps + z.imH := rfl

@[simp] theorem toMatrix_one_one (z : HybridNumber R) : toMatrix z 1 1 = z.re - z.imEps := rfl

/-- The determinant of `toMatrix z` equals the quadratic norm `normSq z`. -/
@[simp] theorem det_toMatrix (z : HybridNumber R) : (toMatrix z).det = normSq z := by
  rw [Matrix.det_fin_two]
  simp only [toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero, toMatrix_one_one, normSq_def]
  ring

/-- The trace of `toMatrix z` equals `2 * z.re`. -/
@[simp] theorem trace_toMatrix (z : HybridNumber R) : (toMatrix z).trace = 2 * z.re := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, toMatrix_zero_zero, toMatrix_one_one]
  ring

private lemma eq_of_two_mul_eq [Invertible (2 : R)] {a b : R} (h : 2 * a = 2 * b) : a = b := by
  simpa [← mul_assoc] using congrArg (⅟ (2 : R) * ·) h

private lemma two_mul_invOf_mul [Invertible (2 : R)] (a : R) :
    2 * (⅟ (2 : R) * a) = a := by
  rw [← mul_assoc, mul_invOf_self, one_mul]

/-- When `2` is invertible in `R`, `toMatrix` upgrades to an `R`-algebra isomorphism
`HybridNumber R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def toMatrixAlgEquiv [Invertible (2 : R)] :
    HybridNumber R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  AlgEquiv.ofBijective toMatrix
    ⟨Function.LeftInverse.injective (g := fun M : Matrix (Fin 2) (Fin 2) R ↦
        { re := ⅟ (2 : R) * (M 0 0 + M 1 1)
          imI := ⅟ (2 : R) * (M 0 0 - M 1 1 + M 0 1 - M 1 0)
          imEps := ⅟ (2 : R) * (M 0 0 - M 1 1)
          imH := ⅟ (2 : R) * (M 0 1 + M 1 0) }) fun z ↦ by
        ext <;> simp only [Fin.isValue, toMatrix_zero_zero, toMatrix_one_one, toMatrix_zero_one,
          toMatrix_one_zero] <;>
        · apply eq_of_two_mul_eq
          rw [two_mul_invOf_mul]
          ring,
      Function.RightInverse.surjective (g := fun M : Matrix (Fin 2) (Fin 2) R ↦
        { re := ⅟ (2 : R) * (M 0 0 + M 1 1)
          imI := ⅟ (2 : R) * (M 0 0 - M 1 1 + M 0 1 - M 1 0)
          imEps := ⅟ (2 : R) * (M 0 0 - M 1 1)
          imH := ⅟ (2 : R) * (M 0 1 + M 1 0) }) fun M ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, toMatrix_zero_zero, toMatrix_zero_one,
            toMatrix_one_zero, toMatrix_one_one] <;>
        · apply eq_of_two_mul_eq
          simp only [mul_neg, mul_add, mul_sub, two_mul_invOf_mul]
          ring⟩

end CommRing

end HybridNumber

end QuaternionAlgebra
