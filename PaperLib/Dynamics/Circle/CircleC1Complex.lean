module

public import PaperLib.Dynamics.Circle.VectorField
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Continuously Differentiable Complex-Valued Maps on the Unit Circle

This module defines the complex commutative Banach algebra $C^1(\mathbb{S}^1, \mathbb{C})$
(`CircleC1ComplexMap`) of $1$-periodic continuously differentiable maps $\varphi : \mathbb{R} \to
\mathbb{C}$ equipped with the $C^1$-norm
$\|\varphi\|_1 = \sup_{x \in [0, 1]} \|\varphi(x)\| + \sup_{x \in [0, 1]} \|\varphi'(x)\|$,
its quotient evaluation and derivative maps on `UnitAddCircle`, the real-to-complex isometric
embedding from `CircleC1VectorField` together with real and imaginary part projections, pointwise
multiplication and reciprocal helpers on `CircleC1VectorField` and `CircleC1ComplexMap`, the
complex exponential map `CircleC1ComplexMap.cexp` with sharp $C^1$ Taylor remainder bounds for pure
imaginary phases $i t \eta$, and non-vacuity witnesses built from $\sin(2\pi x)$.

## Main declarations

- `CircleC1ComplexMap`, `CircleC1ComplexMap.instFunLike`, `CircleC1ComplexMap.toFun_eq_coe`,
  `CircleC1ComplexMap.coe_mk`, `CircleC1ComplexMap.ext_apply`: type of $1$-periodic $C^1$
  complex-valued functions on $\mathbb{R}$.
- `CircleC1ComplexMap.continuous_coe`, `CircleC1ComplexMap.differentiable_coe`,
  `CircleC1ComplexMap.hasDerivAt_coe`, `CircleC1ComplexMap.continuous_deriv`,
  `CircleC1ComplexMap.map_add_one`, `CircleC1ComplexMap.map_add_int`,
  `CircleC1ComplexMap.map_fract`, `CircleC1ComplexMap.periodic_deriv`,
  `CircleC1ComplexMap.deriv_add_int`, `CircleC1ComplexMap.deriv_fract`,
  `CircleC1ComplexMap.toCircle`, `CircleC1ComplexMap.derivToCircle`: regularity, periodicity, and
  quotient circle maps on `UnitAddCircle`.
- `CircleC1ComplexMap.const`, `CircleC1ComplexMap.instCommRing`,
  `CircleC1ComplexMap.instAlgebraComplex`, `CircleC1ComplexMap.instModuleReal`,
  `CircleC1ComplexMap.instIsScalarTowerRealComplex`, `CircleC1ComplexMap.instNormedCommRing`,
  `CircleC1ComplexMap.instNormOneClass`, `CircleC1ComplexMap.instNormedAlgebraComplex`,
  `CircleC1ComplexMap.instNormedSpaceReal`, `CircleC1ComplexMap.instCompleteSpace`,
  `CircleC1ComplexMap.instNontrivial`: commutative complex Banach algebra structure and evaluation /
  derivative rules.
- `CircleC1ComplexMap.ofReal`, `CircleC1ComplexMap.ofRealLI`, `CircleC1ComplexMap.ofRealCLM`,
  `CircleC1ComplexMap.rePart`, `CircleC1ComplexMap.imPart`, `CircleC1VectorField.mul`,
  `CircleC1VectorField.inv`, `CircleC1ComplexMap.inv`: real-to-complex isometric embedding,
  real/imaginary parts, and multiplication/inversion API.
- `CircleC1ComplexMap.cexp`, `CircleC1ComplexMap.cexp_ofReal_norm_le`,
  `CircleC1ComplexMap.cexp_taylor_zero_bound`, `CircleC1ComplexMap.cexp_taylor_one_bound`,
  `CircleC1ComplexMap.cexp_taylor_two_bound`, `CircleC1ComplexMap.sinTwoPiC`: complex
  exponential, $C^1$ Taylor bounds on $e^{i t \eta}$, and concrete non-vacuity witnesses.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ContDiff Topology

/-- A $C^1$ complex-valued map on the unit circle $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$,
represented as a $1$-periodic continuously differentiable map $\varphi : \mathbb{R} \to
\mathbb{C}$. -/
@[ext]
structure CircleC1ComplexMap where
  /-- Underlying $1$-periodic continuously differentiable function $\mathbb{R} \to \mathbb{C}$. -/
  toFun : ℝ → ℂ
  /-- Periodicity with period $1$: $\varphi(x + 1) = \varphi(x)$ for all $x \in \mathbb{R}$. -/
  periodic : Periodic toFun 1
  /-- Continuous differentiability of class $C^1$ on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 1 toFun

namespace CircleC1ComplexMap

/-- Coercion of a `CircleC1ComplexMap` to its underlying function $\mathbb{R} \to \mathbb{C}$. -/
instance instFunLike : FunLike CircleC1ComplexMap ℝ ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- The `toFun` field of a `CircleC1ComplexMap` coincides with its function coercion. -/
@[simp, grind =] lemma toFun_eq_coe (φ : CircleC1ComplexMap) : φ.toFun = ⇑φ := rfl

/-- Function coercion of `CircleC1ComplexMap.mk f hper hcd` recovers `f`. -/
@[simp, grind =] lemma coe_mk (f : ℝ → ℂ) (hper : Periodic f 1) (hcd : ContDiff ℝ 1 f) :
    ⇑(mk f hper hcd) = f := rfl

/-- Pointwise extensionality for `CircleC1ComplexMap`. -/
lemma ext_apply {φ ψ : CircleC1ComplexMap} (h : ∀ x : ℝ, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Every $\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$ is continuous on $\mathbb{R}$. -/
lemma continuous_coe (φ : CircleC1ComplexMap) : Continuous φ := φ.contDiff.continuous

/-- Every $\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$ is real-differentiable everywhere on
$\mathbb{R}$. -/
lemma differentiable_coe (φ : CircleC1ComplexMap) : Differentiable ℝ φ :=
  φ.contDiff.differentiable one_ne_zero

/-- Pointwise derivative witness `HasDerivAt φ (deriv φ x) x` for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$. -/
lemma hasDerivAt_coe (φ : CircleC1ComplexMap) (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  (φ.differentiable_coe x).hasDerivAt

/-- For every $\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$, the derivative
$\varphi' : \mathbb{R} \to \mathbb{C}$ is continuous. -/
lemma continuous_deriv (φ : CircleC1ComplexMap) : Continuous (deriv φ) :=
  φ.contDiff.continuous_deriv_one

/-- Period-$1$ invariance $\varphi(x + 1) = \varphi(x)$ for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$. -/
lemma map_add_one (φ : CircleC1ComplexMap) (x : ℝ) : φ (x + 1) = φ x := φ.periodic x

/-- Integer-translation invariance $\varphi(x + k) = \varphi(x)$ for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$ and $k \in \mathbb{Z}$. -/
lemma map_add_int (φ : CircleC1ComplexMap) (x : ℝ) (k : ℤ) : φ (x + k) = φ x := by
  simpa using φ.periodic.int_mul k x

/-- Fractional-part evaluation $\varphi(\{x\}) = \varphi(x)$ for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$. -/
lemma map_fract (φ : CircleC1ComplexMap) (x : ℝ) : φ (Int.fract x) = φ x := by
  have h := (φ.map_add_int (Int.fract x) ⌊x⌋).symm; rwa [Int.fract_add_floor] at h

/-- For every $\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$, the derivative
$\varphi' : \mathbb{R} \to \mathbb{C}$ is $1$-periodic. -/
lemma periodic_deriv (φ : CircleC1ComplexMap) : Periodic (deriv φ) 1 := fun x ↦ by
  have hfun : (fun u : ℝ ↦ φ (u + 1)) = ⇑φ := funext φ.periodic
  calc
    deriv φ (x + 1) = deriv (fun u : ℝ ↦ φ (u + 1)) x := (deriv_comp_add_const (⇑φ) 1 x).symm
    _ = deriv φ x := by rw [hfun]

/-- Integer-translation invariance $\varphi'(x + k) = \varphi'(x)$ for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$ and $k \in \mathbb{Z}$. -/
lemma deriv_add_int (φ : CircleC1ComplexMap) (x : ℝ) (k : ℤ) :
    deriv φ (x + k) = deriv φ x := by
  simpa using φ.periodic_deriv.int_mul k x

/-- Fractional-part evaluation $\varphi'(\{x\}) = \varphi'(x)$ for
$\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$. -/
lemma deriv_fract (φ : CircleC1ComplexMap) (x : ℝ) : deriv φ (Int.fract x) = deriv φ x := by
  have h := (φ.deriv_add_int (Int.fract x) ⌊x⌋).symm; rwa [Int.fract_add_floor] at h

/-- Quotient evaluation $\bar{\varphi} : \mathbb{S}^1 \to \mathbb{C}$ descending $\varphi$ to
`UnitAddCircle`. -/
noncomputable def toCircle (φ : CircleC1ComplexMap) : UnitAddCircle → ℂ := φ.periodic.lift

/-- Definitional equality for `CircleC1ComplexMap.toCircle`. -/
lemma toCircle_def (φ : CircleC1ComplexMap) : φ.toCircle = φ.periodic.lift := by
  rw [toCircle]

/-- Evaluation of `φ.toCircle` on `(x : UnitAddCircle)` equals `φ x`. -/
@[simp, grind =] lemma toCircle_coe (φ : CircleC1ComplexMap) (x : ℝ) :
    φ.toCircle (x : UnitAddCircle) = φ x := by
  rw [toCircle_def]; exact φ.periodic.lift_coe x

/-- Continuity of the quotient evaluation map $\bar{\varphi} : \mathbb{S}^1 \to \mathbb{C}$ on
`UnitAddCircle`. -/
lemma continuous_toCircle (φ : CircleC1ComplexMap) : Continuous φ.toCircle := by
  rw [toCircle_def]; exact continuous_coinduced_dom.mpr φ.continuous_coe

/-- Quotient derivative $\overline{\varphi'} : \mathbb{S}^1 \to \mathbb{C}$ descending `deriv φ`
to `UnitAddCircle`. -/
noncomputable def derivToCircle (φ : CircleC1ComplexMap) : UnitAddCircle → ℂ :=
  φ.periodic_deriv.lift

/-- Definitional equality for `CircleC1ComplexMap.derivToCircle`. -/
lemma derivToCircle_def (φ : CircleC1ComplexMap) :
    φ.derivToCircle = φ.periodic_deriv.lift := by
  rw [derivToCircle]

/-- Evaluation of `φ.derivToCircle` on `(x : UnitAddCircle)` equals `deriv φ x`. -/
@[simp, grind =] lemma derivToCircle_coe (φ : CircleC1ComplexMap) (x : ℝ) :
    φ.derivToCircle (x : UnitAddCircle) = deriv φ x := by
  rw [derivToCircle_def]; exact φ.periodic_deriv.lift_coe x

/-- Continuity of the quotient derivative map $\overline{\varphi'} : \mathbb{S}^1 \to \mathbb{C}$
on `UnitAddCircle`. -/
lemma continuous_derivToCircle (φ : CircleC1ComplexMap) : Continuous φ.derivToCircle := by
  rw [derivToCircle_def]; exact continuous_coinduced_dom.mpr φ.continuous_deriv

/-- The constant map $x \mapsto c$ in $C^1(\mathbb{S}^1, \mathbb{C})$ for $c \in \mathbb{C}$. -/
def const (c : ℂ) : CircleC1ComplexMap where
  toFun _ := c
  periodic _ := rfl
  contDiff := contDiff_const

/-- Definitional equality for `CircleC1ComplexMap.const`. -/
lemma const_def (c : ℂ) : const c = ⟨fun _ ↦ c, fun _ ↦ rfl, contDiff_const⟩ := by
  rw [const]

/-- Pointwise evaluation of the constant map `const c`. -/
@[simp, grind =] lemma const_apply (c : ℂ) (x : ℝ) : const c x = c := by
  rw [const_def]; rfl

/-- The derivative of a constant circle map `const c` vanishes identically. -/
@[simp, grind =] lemma deriv_const_apply (c : ℂ) (x : ℝ) : deriv (const c) x = 0 := by
  have hfun : ⇑(const c) = fun _ : ℝ ↦ c := funext (const_apply c)
  rw [hfun, deriv_const]

/-- Zero element of $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instZero : Zero CircleC1ComplexMap where zero := const 0

/-- Multiplicative identity of $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instOne : One CircleC1ComplexMap where one := const 1

/-- Pointwise addition on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instAdd : Add CircleC1ComplexMap where
  add φ ψ := ⟨fun x ↦ φ x + ψ x, φ.periodic.add ψ.periodic, φ.contDiff.add ψ.contDiff⟩

/-- Pointwise negation on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instNeg : Neg CircleC1ComplexMap where
  neg φ := ⟨fun x ↦ -φ x, fun x ↦ congr_arg Neg.neg (φ.map_add_one x), φ.contDiff.neg⟩

/-- Pointwise subtraction on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instSub : Sub CircleC1ComplexMap where
  sub φ ψ := ⟨fun x ↦ φ x - ψ x, φ.periodic.sub ψ.periodic, φ.contDiff.sub ψ.contDiff⟩

/-- Pointwise multiplication on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instMul : Mul CircleC1ComplexMap where
  mul φ ψ := ⟨fun x ↦ φ x * ψ x, φ.periodic.mul ψ.periodic, φ.contDiff.mul ψ.contDiff⟩

/-- Pointwise natural power on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instPow : Pow CircleC1ComplexMap ℕ where
  pow φ n := ⟨fun x ↦ φ x ^ n, fun x ↦ congr_arg (· ^ n) (φ.map_add_one x), φ.contDiff.pow n⟩

/-- Natural-number cast into $C^1(\mathbb{S}^1, \mathbb{C})$ as constant maps. -/
instance instNatCast : NatCast CircleC1ComplexMap where
  natCast n := const n

/-- Integer cast into $C^1(\mathbb{S}^1, \mathbb{C})$ as constant maps. -/
instance instIntCast : IntCast CircleC1ComplexMap where
  intCast n := const n

/-- Pointwise $\mathbb{N}$-scalar multiplication on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instSMulNat : SMul ℕ CircleC1ComplexMap where
  smul n φ := ⟨fun x ↦ n • φ x, fun x ↦ congr_arg (n • ·) (φ.map_add_one x), by
    have hfun : (fun x ↦ n • φ x) = fun x ↦ (n : ℂ) * φ x := funext fun x ↦ nsmul_eq_mul n (φ x)
    rw [hfun]
    exact (contDiff_const (c := (n : ℂ))).mul φ.contDiff⟩

/-- Pointwise $\mathbb{Z}$-scalar multiplication on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instSMulInt : SMul ℤ CircleC1ComplexMap where
  smul n φ := ⟨fun x ↦ n • φ x, fun x ↦ congr_arg (n • ·) (φ.map_add_one x), by
    have hfun : (fun x ↦ n • φ x) = fun x ↦ (n : ℂ) * φ x :=
      funext fun x ↦ by rw [zsmul_eq_mul, mul_comm]
    rw [hfun]
    exact (contDiff_const (c := (n : ℂ))).mul φ.contDiff⟩

/-- Commutative ring structure on $C^1(\mathbb{S}^1, \mathbb{C})$ under pointwise operations. -/
instance instCommRing : CommRing CircleC1ComplexMap := fast_instance%
  DFunLike.coe_injective.commRing _
    (funext fun x ↦ by change const 0 x = 0; simp)
    (funext fun x ↦ by change const 1 x = 1; simp)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun n ↦ funext fun x ↦ by change const n x = n; simp)
    (fun n ↦ funext fun x ↦ by change const n x = n; simp)

/-- Pointwise complex scalar multiplication on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instSMulComplex : SMul ℂ CircleC1ComplexMap where
  smul c φ := ⟨fun x ↦ c * φ x, fun x ↦ congr_arg (c * ·) (φ.map_add_one x),
    (contDiff_const (c := c)).mul φ.contDiff⟩

/-- Complex vector space structure on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instModuleComplex : Module ℂ CircleC1ComplexMap where
  one_smul φ := ext_apply fun x ↦ one_mul (φ x)
  mul_smul c d φ := ext_apply fun x ↦ mul_assoc c d (φ x)
  smul_zero c := ext_apply fun x ↦ by change c * const 0 x = const 0 x; simp
  smul_add c φ ψ := ext_apply fun x ↦ mul_add c (φ x) (ψ x)
  add_smul c d φ := ext_apply fun x ↦ add_mul c d (φ x)
  zero_smul φ := ext_apply fun x ↦ by change (0 : ℂ) * φ x = const 0 x; simp

/-- Pointwise real scalar multiplication on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable instance instSMulReal : SMul ℝ CircleC1ComplexMap where
  smul r φ := ⟨fun x ↦ r • φ x, fun x ↦ congr_arg (r • ·) (φ.map_add_one x), by
    have hfun : (fun x ↦ r • φ x) = fun x ↦ (r : ℂ) * φ x :=
      funext fun x ↦ Complex.real_smul
    rw [hfun]
    exact (contDiff_const (c := (r : ℂ))).mul φ.contDiff⟩

/-- Real vector space structure on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable instance instModuleReal : Module ℝ CircleC1ComplexMap where
  one_smul φ := ext_apply fun x ↦ one_smul ℝ (φ x)
  mul_smul r s φ := ext_apply fun x ↦ mul_smul r s (φ x)
  smul_zero r := ext_apply fun x ↦ by change r • const 0 x = const 0 x; simp
  smul_add r φ ψ := ext_apply fun x ↦ smul_add r (φ x) (ψ x)
  add_smul r s φ := ext_apply fun x ↦ add_smul r s (φ x)
  zero_smul φ := ext_apply fun x ↦ by change (0 : ℝ) • φ x = const 0 x; simp

/-- Scalar tower compatibility for $\mathbb{R} \to \mathbb{C} \to C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ CircleC1ComplexMap where
  smul_assoc r c φ := ext_apply fun x ↦ by
    change (r • c) * φ x = r • (c * φ x)
    rw [Complex.real_smul, Complex.real_smul, mul_assoc]

/-- Commutative $\mathbb{C}$-algebra structure on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
instance instAlgebraComplex : Algebra ℂ CircleC1ComplexMap where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' c d := ext_apply fun x ↦ by
        change const (c * d) x = const c x * const d x; simp
      map_zero' := rfl
      map_add' c d := ext_apply fun x ↦ by
        change const (c + d) x = const c x + const d x; simp }
  commutes' c φ := ext_apply fun x ↦ by
    change const c x * φ x = φ x * const c x
    rw [const_apply, mul_comm]
  smul_def' c φ := ext_apply fun x ↦ by
    change c * φ x = const c x * φ x
    rw [const_apply]

/-- Pointwise evaluation of the zero map. -/
@[simp, grind =] lemma zero_apply (x : ℝ) : (0 : CircleC1ComplexMap) x = 0 := by
  change const 0 x = 0; simp

/-- Pointwise evaluation of the unit map. -/
@[simp, grind =] lemma one_apply (x : ℝ) : (1 : CircleC1ComplexMap) x = 1 := by
  change const 1 x = 1; simp

/-- Pointwise evaluation of a sum. -/
@[simp, grind =] lemma add_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise evaluation of a negation. -/
@[simp, grind =] lemma neg_apply (φ : CircleC1ComplexMap) (x : ℝ) : (-φ) x = -φ x := rfl

/-- Pointwise evaluation of a difference. -/
@[simp, grind =] lemma sub_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    (φ - ψ) x = φ x - ψ x := rfl

/-- Pointwise evaluation of a product. -/
@[simp, grind =] lemma mul_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    (φ * ψ) x = φ x * ψ x := rfl

/-- Pointwise evaluation of a natural power. -/
@[simp, grind =] lemma pow_apply (φ : CircleC1ComplexMap) (n : ℕ) (x : ℝ) :
    (φ ^ n) x = φ x ^ n := rfl

/-- Pointwise evaluation of a natural cast. -/
@[simp, grind =] lemma natCast_apply (n : ℕ) (x : ℝ) : (n : CircleC1ComplexMap) x = n := by
  change const n x = n; simp

/-- Pointwise evaluation of an integer cast. -/
@[simp, grind =] lemma intCast_apply (n : ℤ) (x : ℝ) : (n : CircleC1ComplexMap) x = n := by
  change const n x = n; simp

/-- Pointwise evaluation of a complex scalar multiple. -/
@[simp, grind =] lemma smul_apply (c : ℂ) (φ : CircleC1ComplexMap) (x : ℝ) :
    (c • φ) x = c * φ x := rfl

/-- Pointwise evaluation of a real scalar multiple. -/
@[simp, grind =] lemma realSmul_apply (r : ℝ) (φ : CircleC1ComplexMap) (x : ℝ) :
    (r • φ) x = (r : ℂ) * φ x := Complex.real_smul

/-- Pointwise evaluation of `algebraMap ℂ CircleC1ComplexMap c`. -/
@[simp, grind =] lemma algebraMap_apply (c : ℂ) (x : ℝ) :
    algebraMap ℂ CircleC1ComplexMap c x = c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, mul_one]

/-- The zero element coincides with `const 0`. -/
lemma zero_eq_const : (0 : CircleC1ComplexMap) = const 0 := by rfl

/-- The unit element coincides with `const 1`. -/
lemma one_eq_const : (1 : CircleC1ComplexMap) = const 1 := by rfl

/-- `algebraMap ℂ CircleC1ComplexMap c` coincides with `const c`. -/
lemma algebraMap_eq_const (c : ℂ) : algebraMap ℂ CircleC1ComplexMap c = const c :=
  ext_apply fun x ↦ by simp

private lemma coe_add_fun (φ ψ : CircleC1ComplexMap) : ⇑(φ + ψ) = fun x ↦ φ x + ψ x := rfl

private lemma coe_neg_fun (φ : CircleC1ComplexMap) : ⇑(-φ) = fun x ↦ -φ x := rfl

private lemma coe_sub_fun (φ ψ : CircleC1ComplexMap) : ⇑(φ - ψ) = fun x ↦ φ x - ψ x := rfl

private lemma coe_mul_fun (φ ψ : CircleC1ComplexMap) : ⇑(φ * ψ) = fun x ↦ φ x * ψ x := rfl

private lemma coe_pow_fun (φ : CircleC1ComplexMap) (n : ℕ) : ⇑(φ ^ n) = fun x ↦ φ x ^ n := rfl

private lemma coe_smul_fun (c : ℂ) (φ : CircleC1ComplexMap) : ⇑(c • φ) = fun x ↦ c * φ x := rfl

private lemma coe_realSmul_fun (r : ℝ) (φ : CircleC1ComplexMap) :
    ⇑(r • φ) = fun x ↦ r • φ x := rfl

/-- Pointwise derivative of the zero map. -/
@[simp, grind =] lemma deriv_zero_apply (x : ℝ) :
    deriv (0 : CircleC1ComplexMap) x = 0 := by
  rw [zero_eq_const, deriv_const_apply]

/-- Pointwise derivative of the constant unit map. -/
@[simp, grind =] lemma deriv_one_apply (x : ℝ) :
    deriv (1 : CircleC1ComplexMap) x = 0 := by
  rw [one_eq_const, deriv_const_apply]

/-- Pointwise additivity of `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_add_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    deriv (φ + ψ) x = deriv φ x + deriv ψ x :=
  coe_add_fun φ ψ ▸ ((φ.hasDerivAt_coe x).add (ψ.hasDerivAt_coe x)).deriv

/-- Pointwise negation formula for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_neg_apply (φ : CircleC1ComplexMap) (x : ℝ) : deriv (-φ) x = -deriv φ x :=
  coe_neg_fun φ ▸ (φ.hasDerivAt_coe x).neg.deriv

/-- Pointwise subtraction formula for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_sub_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    deriv (φ - ψ) x = deriv φ x - deriv ψ x :=
  coe_sub_fun φ ψ ▸ ((φ.hasDerivAt_coe x).sub (ψ.hasDerivAt_coe x)).deriv

/-- Pointwise product rule for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_mul_apply (φ ψ : CircleC1ComplexMap) (x : ℝ) :
    deriv (φ * ψ) x = deriv φ x * ψ x + φ x * deriv ψ x :=
  coe_mul_fun φ ψ ▸ ((φ.hasDerivAt_coe x).mul (ψ.hasDerivAt_coe x)).deriv

/-- Pointwise power rule for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_pow_apply (φ : CircleC1ComplexMap) (n : ℕ) (x : ℝ) :
    deriv (φ ^ n) x = n * φ x ^ (n - 1) * deriv φ x :=
  coe_pow_fun φ n ▸ ((φ.hasDerivAt_coe x).pow n).deriv

/-- Pointwise complex scalar-multiplication formula for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_smul_apply (c : ℂ) (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv (c • φ) x = c * deriv φ x :=
  coe_smul_fun c φ ▸ ((φ.hasDerivAt_coe x).const_mul c).deriv

/-- Pointwise real scalar-multiplication formula for `deriv` on `CircleC1ComplexMap`. -/
lemma deriv_realSmul_apply (r : ℝ) (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv (r • φ) x = (r : ℂ) * deriv φ x := by
  rw [coe_realSmul_fun]
  have h : HasDerivAt (fun u : ℝ ↦ r • φ u) (r • deriv φ x) x :=
    (φ.hasDerivAt_coe x).const_smul r
  rw [h.deriv, Complex.real_smul]

private lemma nonempty_norm_image_Icc (g : ℝ → ℂ) :
    ((fun x : ℝ ↦ ‖g x‖) '' Icc 0 1).Nonempty := ⟨‖g 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma bddAbove_norm_image_Icc {g : ℝ → ℂ} (hg : Continuous g) :
    BddAbove ((fun x : ℝ ↦ ‖g x‖) '' Icc 0 1) := (isCompact_Icc.image hg.norm).bddAbove

private lemma norm_image_Icc_eq_lift_image_univ {g : ℝ → ℂ} (hg : Periodic g 1) :
    (fun x : ℝ ↦ ‖g x‖) '' Icc 0 1 = (fun p : UnitAddCircle ↦ ‖hg.lift p‖) '' univ := by
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨(x : UnitAddCircle), trivial, congr_arg norm (hg.lift_coe x)⟩
  · rintro ⟨p, -, rfl⟩
    let u := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)
    have hu : u ∈ Ico (0 : ℝ) 1 := by simpa [u] using (AddCircle.equivIco (1 : ℝ) 0 p).property
    have hcoe : (u : UnitAddCircle) = p := AddCircle.coe_equivIco
    refine ⟨u, ⟨hu.1, hu.2.le⟩, ?_⟩
    dsimp only
    rw [← hcoe, hg.lift_coe]

/-- The $C^1$-norm $\|\varphi\|_1 = \sup_{x \in [0, 1]} \|\varphi(x)\| +
\sup_{x \in [0, 1]} \|\varphi'(x)\|$ on `CircleC1ComplexMap`. -/
noncomputable instance instNorm : Norm CircleC1ComplexMap where
  norm φ := sSup ((fun x : ℝ ↦ ‖φ x‖) '' Icc 0 1) +
    sSup ((fun x : ℝ ↦ ‖deriv φ x‖) '' Icc 0 1)

/-- Explicit $[0, 1]$ supremum formula for the $C^1$-norm on `CircleC1ComplexMap`. -/
@[grind =]
lemma norm_def (φ : CircleC1ComplexMap) :
    ‖φ‖ = sSup ((fun x : ℝ ↦ ‖φ x‖) '' Icc 0 1) +
      sSup ((fun x : ℝ ↦ ‖deriv φ x‖) '' Icc 0 1) := rfl

/-- Circle-supremum formula for the $C^1$-norm on `CircleC1ComplexMap`. -/
theorem norm_eq_circle_sSup (φ : CircleC1ComplexMap) :
    ‖φ‖ = sSup ((fun p : UnitAddCircle ↦ ‖φ.toCircle p‖) '' univ) +
      sSup ((fun p : UnitAddCircle ↦ ‖φ.derivToCircle p‖) '' univ) := by
  have hp : Periodic (⇑φ) 1 := φ.periodic
  rw [norm_def, toCircle_def, derivToCircle_def,
    norm_image_Icc_eq_lift_image_univ hp, norm_image_Icc_eq_lift_image_univ φ.periodic_deriv]

private lemma sSup_norm_Icc_nonneg {g : ℝ → ℂ} (hg : Continuous g) :
    0 ≤ sSup ((fun x : ℝ ↦ ‖g x‖) '' Icc 0 1) :=
  (norm_nonneg (g 0)).trans <|
    le_csSup (bddAbove_norm_image_Icc hg) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma norm_apply_le_sSup (φ : CircleC1ComplexMap) (x : ℝ) :
    ‖φ x‖ ≤ sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1) := by
  rw [← φ.map_fract x]
  exact le_csSup (bddAbove_norm_image_Icc φ.continuous_coe)
    ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

private lemma norm_deriv_le_sSup (φ : CircleC1ComplexMap) (x : ℝ) :
    ‖deriv φ x‖ ≤ sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1) := by
  rw [← φ.deriv_fract x]
  exact le_csSup (bddAbove_norm_image_Icc φ.continuous_deriv)
    ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

/-- Pointwise $C^0$ bound: $\|\varphi(x)\| \le \|\varphi\|_1$. -/
theorem norm_apply_le_norm (φ : CircleC1ComplexMap) (x : ℝ) : ‖φ x‖ ≤ ‖φ‖ := by
  rw [norm_def]
  linarith [φ.norm_apply_le_sSup x, sSup_norm_Icc_nonneg φ.continuous_deriv]

/-- Pointwise derivative bound: $\|\varphi'(x)\| \le \|\varphi\|_1$. -/
theorem norm_deriv_le_norm (φ : CircleC1ComplexMap) (x : ℝ) : ‖deriv φ x‖ ≤ ‖φ‖ := by
  rw [norm_def]
  linarith [φ.norm_deriv_le_sSup x, sSup_norm_Icc_nonneg φ.continuous_coe]

/-- Pointwise circle bound: $\|\bar{\varphi}(p)\| \le \|\varphi\|_1$. -/
theorem norm_toCircle_le_norm (φ : CircleC1ComplexMap) (p : UnitAddCircle) :
    ‖φ.toCircle p‖ ≤ ‖φ‖ := by
  induction p using QuotientAddGroup.induction_on with
  | H x => simpa only [toCircle_coe] using φ.norm_apply_le_norm x

/-- Pointwise circle derivative bound: $\|\overline{\varphi'}(p)\| \le \|\varphi\|_1$. -/
theorem norm_derivToCircle_le_norm (φ : CircleC1ComplexMap) (p : UnitAddCircle) :
    ‖φ.derivToCircle p‖ ≤ ‖φ‖ := by
  induction p using QuotientAddGroup.induction_on with
  | H x => simpa only [derivToCircle_coe] using φ.norm_deriv_le_norm x

/-- Upper bound criterion for the $C^1$-norm from uniform bounds on $[0, 1]$. -/
lemma norm_le_of_bounds {φ : CircleC1ComplexMap} {A B : ℝ}
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, ‖φ x‖ ≤ A)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv φ x‖ ≤ B) :
    ‖φ‖ ≤ A + B := by
  rw [norm_def]
  refine add_le_add ?_ ?_
  · refine csSup_le (nonempty_norm_image_Icc φ) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hA x hx
  · refine csSup_le (nonempty_norm_image_Icc (deriv φ)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hB x hx

/-- For every $c \in \mathbb{C}$, the $C^1$-norm of `const c` equals `‖c‖`. -/
@[simp, grind =]
theorem norm_const (c : ℂ) : ‖const c‖ = ‖c‖ := by
  apply le_antisymm
  · simpa only [add_zero] using norm_le_of_bounds (φ := const c) (A := ‖c‖) (B := 0)
      (fun x _ ↦ by simp) (fun x _ ↦ by simp)
  · simpa only [const_apply] using (const c).norm_apply_le_norm 0

private lemma norm_zero_eq : ‖(0 : CircleC1ComplexMap)‖ = 0 := by
  rw [zero_eq_const, norm_const, norm_zero]

private lemma norm_neg_eq (φ : CircleC1ComplexMap) : ‖-φ‖ = ‖φ‖ := by
  have hle : ∀ ψ : CircleC1ComplexMap, ‖-ψ‖ ≤ ‖ψ‖ := fun ψ ↦ by
    rw [norm_def]
    refine norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · rw [neg_apply, norm_neg]; exact ψ.norm_apply_le_sSup x
    · rw [deriv_neg_apply, norm_neg]; exact ψ.norm_deriv_le_sSup x
  exact le_antisymm (hle φ) (by simpa only [neg_neg] using hle (-φ))

private lemma norm_add_le_add (φ ψ : CircleC1ComplexMap) : ‖φ + ψ‖ ≤ ‖φ‖ + ‖ψ‖ := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(φ + ψ) x‖ ≤ sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ ‖ψ u‖) '' Icc 0 1) := fun x _ ↦ by
    rw [add_apply]
    exact (norm_add_le (φ x) (ψ x)).trans
      (add_le_add (φ.norm_apply_le_sSup x) (ψ.norm_apply_le_sSup x))
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (φ + ψ) x‖ ≤ sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ ‖deriv ψ u‖) '' Icc 0 1) := fun x _ ↦ by
    rw [deriv_add_apply]
    exact (norm_add_le _ _).trans (add_le_add (φ.norm_deriv_le_sSup x) (ψ.norm_deriv_le_sSup x))
  calc
    ‖φ + ψ‖ ≤ (sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ ‖ψ u‖) '' Icc 0 1)) +
        (sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ ‖deriv ψ u‖) '' Icc 0 1)) := norm_le_of_bounds h1 h2
    _ = ‖φ‖ + ‖ψ‖ := by rw [norm_def, norm_def]; ring

/-- Normed additive commutative group structure on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup CircleC1ComplexMap where
  dist φ ψ := ‖-φ + ψ‖
  dist_self φ := by rw [neg_add_cancel, norm_zero_eq]
  dist_comm φ ψ := by rw [show -φ + ψ = -(-ψ + φ) by abel, norm_neg_eq]
  dist_triangle φ ψ χ := by
    rw [show -φ + χ = (-φ + ψ) + (-ψ + χ) by abel]
    exact norm_add_le_add (-φ + ψ) (-ψ + χ)
  eq_of_dist_eq_zero {φ ψ} h := ext_apply fun x ↦ by
    have h0 : (-φ + ψ) x = 0 := norm_le_zero_iff.mp (h ▸ (-φ + ψ).norm_apply_le_norm x)
    rw [add_apply, neg_apply, neg_add_eq_zero] at h0
    exact h0
  dist_eq _ _ := rfl

/-- Normed commutative ring structure on $C^1(\mathbb{S}^1, \mathbb{C})$ under the $C^1$-norm,
satisfying $\|\varphi \psi\|_1 \le \|\varphi\|_1 \|\psi\|_1$. -/
noncomputable instance instNormedCommRing : NormedCommRing CircleC1ComplexMap where
  __ := instCommRing
  __ := instNormedAddCommGroup
  norm_mul_le φ ψ := by
    set a₀ := sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1)
    set a₁ := sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1)
    set b₀ := sSup ((fun u : ℝ ↦ ‖ψ u‖) '' Icc 0 1)
    set b₁ := sSup ((fun u : ℝ ↦ ‖deriv ψ u‖) '' Icc 0 1)
    have ha₁ : 0 ≤ a₁ := sSup_norm_Icc_nonneg φ.continuous_deriv
    have hb₁ : 0 ≤ b₁ := sSup_norm_Icc_nonneg ψ.continuous_deriv
    have hval : ∀ x ∈ Icc (0 : ℝ) 1, ‖(φ * ψ) x‖ ≤ a₀ * b₀ := fun x _ ↦ by
      rw [mul_apply, norm_mul]
      exact mul_le_mul (φ.norm_apply_le_sSup x) (ψ.norm_apply_le_sSup x) (norm_nonneg _)
        (sSup_norm_Icc_nonneg φ.continuous_coe)
    have hder : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv (φ * ψ) x‖ ≤ a₁ * b₀ + a₀ * b₁ := fun x _ ↦ by
      rw [deriv_mul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul (φ.norm_deriv_le_sSup x) (ψ.norm_apply_le_sSup x) (norm_nonneg _) ha₁)
        (mul_le_mul (φ.norm_apply_le_sSup x) (ψ.norm_deriv_le_sSup x) (norm_nonneg _)
          (sSup_norm_Icc_nonneg φ.continuous_coe))
    calc
      ‖φ * ψ‖ ≤ a₀ * b₀ + (a₁ * b₀ + a₀ * b₁) := norm_le_of_bounds hval hder
      _ ≤ a₀ * b₀ + (a₁ * b₀ + a₀ * b₁) + a₁ * b₁ := le_add_of_nonneg_right (mul_nonneg ha₁ hb₁)
      _ = ‖φ‖ * ‖ψ‖ := by rw [norm_def, norm_def]; ring

/-- The unit constant map $1$ has $C^1$-norm $1$. -/
instance instNormOneClass : NormOneClass CircleC1ComplexMap where
  norm_one := by rw [one_eq_const, norm_const, norm_one]

/-- Explicit equality `‖(1 : CircleC1ComplexMap)‖ = 1`. -/
theorem norm_one : ‖(1 : CircleC1ComplexMap)‖ = 1 := NormOneClass.norm_one

/-- Normed $\mathbb{C}$-algebra structure on $C^1(\mathbb{S}^1, \mathbb{C})$ (also providing
`NormedSpace ℂ CircleC1ComplexMap`). -/
noncomputable instance instNormedAlgebraComplex :
    NormedAlgebra ℂ CircleC1ComplexMap where
  __ := instAlgebraComplex
  norm_smul_le c φ := by
    refine (norm_le_of_bounds
      (A := ‖c‖ * sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1))
      (B := ‖c‖ * sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1)) ?_ ?_).trans_eq ?_
    · intro x _
      rw [smul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (φ.norm_apply_le_sSup x) (norm_nonneg c)
    · intro x _
      rw [deriv_smul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (φ.norm_deriv_le_sSup x) (norm_nonneg c)
    · rw [norm_def, mul_add]

/-- Real normed vector space structure on $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ CircleC1ComplexMap where
  __ := instModuleReal
  norm_smul_le r φ := by
    rw [Real.norm_eq_abs]
    refine (norm_le_of_bounds
      (A := |r| * sSup ((fun u : ℝ ↦ ‖φ u‖) '' Icc 0 1))
      (B := |r| * sSup ((fun u : ℝ ↦ ‖deriv φ u‖) '' Icc 0 1)) ?_ ?_).trans_eq ?_
    · intro x _
      rw [realSmul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (φ.norm_apply_le_sSup x) (abs_nonneg r)
    · intro x _
      rw [deriv_realSmul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (φ.norm_deriv_le_sSup x) (abs_nonneg r)
    · rw [norm_def, mul_add]

private lemma cauchySeq_eval_of_le_norm {u : ℕ → CircleC1ComplexMap} (hu : CauchySeq u)
    (Φ : CircleC1ComplexMap → ℂ) (hsub : ∀ φ ψ, Φ (φ - ψ) = Φ φ - Φ ψ)
    (hle : ∀ φ, ‖Φ φ‖ ≤ ‖φ‖) :
    CauchySeq (fun n ↦ Φ (u n)) :=
  Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← hsub]
    exact (hle (u m - u n)).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)

/-- Completeness of $C^1(\mathbb{S}^1, \mathbb{C})$ under the $C^1$-norm, making
`CircleC1ComplexMap` a commutative complex Banach algebra. -/
instance instCompleteSpace : CompleteSpace CircleC1ComplexMap where
  complete {F} hF :=
    (Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
      have hc_val : ∀ x : ℝ, CauchySeq (fun n ↦ u n x) := fun x ↦
        cauchySeq_eval_of_le_norm hu (fun φ ↦ φ x) (fun φ ψ ↦ sub_apply φ ψ x)
          (fun φ ↦ φ.norm_apply_le_norm x)
      have hc_der : ∀ x : ℝ, CauchySeq (fun n ↦ deriv (u n) x) := fun x ↦
        cauchySeq_eval_of_le_norm hu (fun φ ↦ deriv φ x) (fun φ ψ ↦ deriv_sub_apply φ ψ x)
          (fun φ ↦ φ.norm_deriv_le_norm x)
      choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hc_val x)
      choose g' hg' using fun x ↦ cauchySeq_tendsto_of_complete (hc_der x)
      have hbound : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
          ‖u n x - g x‖ ≤ ε ∧ ‖deriv (u n) x - g' x‖ ≤ ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun n hn x ↦ ⟨?_, ?_⟩⟩
        · refine le_of_tendsto ((tendsto_const_nhds.sub (hg x)).norm)
            (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
          rw [← sub_apply]
          exact ((u n - u m).norm_apply_le_norm x).trans
            (by simpa only [dist_eq_norm] using (hN n hn m hm).le)
        · refine le_of_tendsto ((tendsto_const_nhds.sub (hg' x)).norm)
            (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
          rw [← deriv_sub_apply]
          exact ((u n - u m).norm_deriv_le_norm x).trans
            (by simpa only [dist_eq_norm] using (hN n hn m hm).le)
      have hunif_der : TendstoUniformly (fun n x ↦ deriv (u n) x) g' atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
        refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
        rw [dist_eq_norm, norm_sub_rev]
        exact (hN n hn x).2.trans_lt (half_lt_self hε)
      have hg_per : Periodic g 1 := fun x ↦
        tendsto_nhds_unique (by simpa only [map_add_one] using hg (x + 1)) (hg x)
      have hhasDeriv : ∀ x : ℝ, HasDerivAt g (g' x) x :=
        hasDerivAt_of_tendstoUniformly hunif_der
          (Eventually.of_forall fun n x ↦ (u n).hasDerivAt_coe x) hg
      have hg_diff : Differentiable ℝ g := fun x ↦ (hhasDeriv x).differentiableAt
      have hg_deriv_eq : deriv g = g' := funext fun x ↦ (hhasDeriv x).deriv
      have hg'_cont : Continuous g' :=
        hunif_der.continuous (Eventually.of_forall fun n ↦ (u n).continuous_deriv).frequently
      have hg_cd : ContDiff ℝ 1 g := by
        rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
        exact ⟨hg_diff, fun h ↦ absurd h (by simp), hg_deriv_eq ▸ contDiff_zero.mpr hg'_cont⟩
      let limMap : CircleC1ComplexMap := ⟨g, hg_per, hg_cd⟩
      refine ⟨limMap, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hbound (ε / 3) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hle : ‖u n - limMap‖ ≤ ε / 3 + ε / 3 :=
        norm_le_of_bounds
          (fun x _ ↦ by simpa only [sub_apply, limMap, coe_mk] using (hN n hn x).1)
          (fun x _ ↦ by
            rw [deriv_sub_apply, show ⇑limMap = g from rfl, hg_deriv_eq]
            exact (hN n hn x).2)
      linarith).complete hF

/-- Nontriviality of $C^1(\mathbb{S}^1, \mathbb{C})$, witnessed by $0 \ne 1$. -/
instance instNontrivial : Nontrivial CircleC1ComplexMap := NormOneClass.nontrivial

/-! ### Real-to-Complex Bridge and Real/Imaginary Parts -/

/-- Canonical embedding of a real circle vector field `CircleC1VectorField` into
`CircleC1ComplexMap`. -/
def ofReal (f : CircleC1VectorField) : CircleC1ComplexMap where
  toFun x := (f x : ℂ)
  periodic x := by dsimp only; rw [f.map_add_one x]
  contDiff := Complex.ofRealCLM.contDiff.comp f.contDiff

/-- Definitional equality for `CircleC1ComplexMap.ofReal`. -/
lemma ofReal_def (f : CircleC1VectorField) :
    ⇑(ofReal f) = fun x : ℝ ↦ (f x : ℂ) := by
  ext x; rw [ofReal]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.ofReal`. -/
@[simp, grind =] lemma ofReal_apply (f : CircleC1VectorField) (x : ℝ) :
    ofReal f x = (f x : ℂ) := by
  rw [ofReal_def]

/-- Pointwise derivative of `CircleC1ComplexMap.ofReal`. -/
lemma deriv_ofReal_apply (f : CircleC1VectorField) (x : ℝ) :
    deriv (ofReal f) x = ((deriv f x : ℝ) : ℂ) := by
  rw [ofReal_def]
  exact (f.hasDerivAt_coe x).ofReal_comp.deriv

/-- The real-to-complex embedding `ofReal` preserves the $C^1$-norm. -/
@[simp, grind =]
theorem norm_ofReal (f : CircleC1VectorField) : ‖ofReal f‖ = ‖f‖ := by
  rw [norm_def, CircleC1VectorField.norm_def]
  congr 1
  · congr 1; ext r
    simp [ofReal_apply]
  · congr 1; ext r
    simp [deriv_ofReal_apply]

/-- `ofReal` sends `0` to `0`. -/
@[simp, grind =] lemma ofReal_zero : ofReal 0 = 0 := ext_apply fun _ ↦ by simp

/-- `ofReal` sends `const 1` to `1`. -/
lemma ofReal_one : ofReal (CircleC1VectorField.const 1) = 1 :=
  ext_apply fun _ ↦ by simp

/-- `ofReal` preserves addition. -/
@[simp, grind =] lemma ofReal_add (f g : CircleC1VectorField) :
    ofReal (f + g) = ofReal f + ofReal g := ext_apply fun x ↦ by simp

/-- `ofReal` preserves negation. -/
@[simp, grind =] lemma ofReal_neg (f : CircleC1VectorField) : ofReal (-f) = -ofReal f :=
  ext_apply fun x ↦ by simp

/-- `ofReal` preserves subtraction. -/
@[simp, grind =] lemma ofReal_sub (f g : CircleC1VectorField) :
    ofReal (f - g) = ofReal f - ofReal g := ext_apply fun x ↦ by simp

/-- `ofReal` preserves real scalar multiplication. -/
@[simp, grind =] lemma ofReal_smul (r : ℝ) (f : CircleC1VectorField) :
    ofReal (r • f) = r • ofReal f := ext_apply fun x ↦ by simp

/-- `ofReal` sends `CircleC1VectorField.const r` to `const (r : ℂ)`. -/
@[simp, grind =] lemma ofReal_const (r : ℝ) :
    ofReal (CircleC1VectorField.const r) = const (r : ℂ) := ext_apply fun _ ↦ by simp

/-- The canonical real linear isometry `CircleC1VectorField →ₗᵢ[ℝ] CircleC1ComplexMap`. -/
noncomputable def ofRealLI : CircleC1VectorField →ₗᵢ[ℝ] CircleC1ComplexMap where
  toFun := ofReal
  map_add' := ofReal_add
  map_smul' := ofReal_smul
  norm_map' := norm_ofReal

/-- Definitional equality for `CircleC1ComplexMap.ofRealLI`. -/
lemma ofRealLI_def (f : CircleC1VectorField) : ofRealLI f = ofReal f := by
  rw [ofRealLI]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.ofRealLI`. -/
@[simp, grind =] lemma ofRealLI_apply (f : CircleC1VectorField) : ofRealLI f = ofReal f := by
  rw [ofRealLI_def]

/-- The canonical continuous real-linear embedding
`CircleC1VectorField →L[ℝ] CircleC1ComplexMap`. -/
noncomputable def ofRealCLM : CircleC1VectorField →L[ℝ] CircleC1ComplexMap :=
  ofRealLI.toContinuousLinearMap

/-- Definitional equality for `CircleC1ComplexMap.ofRealCLM`. -/
lemma ofRealCLM_def : ofRealCLM = ofRealLI.toContinuousLinearMap := by
  rw [ofRealCLM]

/-- Evaluation of `CircleC1ComplexMap.ofRealCLM`. -/
@[simp, grind =] lemma ofRealCLM_apply (f : CircleC1VectorField) :
    ofRealCLM f = ofReal f := by
  rw [ofRealCLM_def]; simp

/-- Norm preservation for `CircleC1ComplexMap.ofRealCLM`. -/
lemma norm_ofRealCLM_apply (f : CircleC1VectorField) :
    ‖ofRealCLM f‖ = ‖f‖ := by
  rw [ofRealCLM_apply, norm_ofReal]

/-- Real part projection `CircleC1ComplexMap → CircleC1VectorField`. -/
def rePart (φ : CircleC1ComplexMap) : CircleC1VectorField where
  toFun x := (φ x).re
  periodic x := by dsimp only; rw [φ.map_add_one x]
  contDiff := Complex.reCLM.contDiff.comp φ.contDiff

/-- Definitional equality for `CircleC1ComplexMap.rePart`. -/
lemma rePart_def (φ : CircleC1ComplexMap) : ⇑(rePart φ) = fun x : ℝ ↦ (φ x).re := by
  ext x; rw [rePart]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.rePart`. -/
@[simp, grind =] lemma rePart_apply (φ : CircleC1ComplexMap) (x : ℝ) :
    rePart φ x = (φ x).re := by
  rw [rePart_def]

/-- Pointwise derivative of `CircleC1ComplexMap.rePart`. -/
lemma deriv_rePart_apply (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv (rePart φ) x = (deriv φ x).re := by
  rw [rePart_def]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (φ.hasDerivAt_coe x)).deriv

/-- The $C^1$-norm of `rePart φ` is bounded by `‖φ‖`. -/
theorem norm_rePart_le (φ : CircleC1ComplexMap) : ‖rePart φ‖ ≤ ‖φ‖ := by
  rw [norm_def]
  refine CircleC1VectorField.norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · rw [rePart_apply]
    exact (Complex.abs_re_le_norm (φ x)).trans (φ.norm_apply_le_sSup x)
  · rw [deriv_rePart_apply]
    exact (Complex.abs_re_le_norm (deriv φ x)).trans (φ.norm_deriv_le_sSup x)

/-- Real part of `ofReal f` recovers `f`. -/
@[simp, grind =] lemma rePart_ofReal (f : CircleC1VectorField) : rePart (ofReal f) = f := by
  ext x; simp

/-- Imaginary part projection `CircleC1ComplexMap → CircleC1VectorField`. -/
def imPart (φ : CircleC1ComplexMap) : CircleC1VectorField where
  toFun x := (φ x).im
  periodic x := by dsimp only; rw [φ.map_add_one x]
  contDiff := Complex.imCLM.contDiff.comp φ.contDiff

/-- Definitional equality for `CircleC1ComplexMap.imPart`. -/
lemma imPart_def (φ : CircleC1ComplexMap) : ⇑(imPart φ) = fun x : ℝ ↦ (φ x).im := by
  ext x; rw [imPart]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.imPart`. -/
@[simp, grind =] lemma imPart_apply (φ : CircleC1ComplexMap) (x : ℝ) :
    imPart φ x = (φ x).im := by
  rw [imPart_def]

/-- Pointwise derivative of `CircleC1ComplexMap.imPart`. -/
lemma deriv_imPart_apply (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv (imPart φ) x = (deriv φ x).im := by
  rw [imPart_def]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (φ.hasDerivAt_coe x)).deriv

/-- The $C^1$-norm of `imPart φ` is bounded by `‖φ‖`. -/
theorem norm_imPart_le (φ : CircleC1ComplexMap) : ‖imPart φ‖ ≤ ‖φ‖ := by
  rw [norm_def]
  refine CircleC1VectorField.norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · rw [imPart_apply]
    exact (Complex.abs_im_le_norm (φ x)).trans (φ.norm_apply_le_sSup x)
  · rw [deriv_imPart_apply]
    exact (Complex.abs_im_le_norm (deriv φ x)).trans (φ.norm_deriv_le_sSup x)

/-- Imaginary part of `ofReal f` vanishes. -/
@[simp, grind =] lemma imPart_ofReal (f : CircleC1VectorField) : imPart (ofReal f) = 0 := by
  ext x; simp

/-- Decomposition of $\varphi \in C^1(\mathbb{S}^1, \mathbb{C})$ into its real and imaginary
parts: $\varphi = \mathrm{ofReal}(\mathrm{Re}\,\varphi) + i \cdot \mathrm{ofReal}(\mathrm{Im}\,
\varphi)$. -/
theorem ofReal_rePart_add_I_smul_imPart (φ : CircleC1ComplexMap) :
    ofReal (rePart φ) + Complex.I • ofReal (imPart φ) = φ := by
  apply ext_apply
  intro x
  simp only [add_apply, smul_apply, ofReal_apply, rePart_apply, imPart_apply]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-! ### Complex Exponential and Sharp $C^1$ Taylor Bounds -/

/-- Pointwise complex exponential $\varphi \mapsto e^\varphi$ in $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable def cexp (φ : CircleC1ComplexMap) : CircleC1ComplexMap where
  toFun x := Complex.exp (φ x)
  periodic x := by dsimp only; rw [φ.map_add_one x]
  contDiff := φ.contDiff.cexp

/-- Definitional equality for `CircleC1ComplexMap.cexp`. -/
lemma cexp_def (φ : CircleC1ComplexMap) :
    ⇑(cexp φ) = fun x : ℝ ↦ Complex.exp (φ x) := by
  ext x; rw [cexp]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.cexp`. -/
@[simp, grind =] lemma cexp_apply (φ : CircleC1ComplexMap) (x : ℝ) :
    cexp φ x = Complex.exp (φ x) := by
  rw [cexp_def]

/-- Pointwise derivative of `CircleC1ComplexMap.cexp`. -/
lemma deriv_cexp (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv (cexp φ) x = Complex.exp (φ x) * deriv φ x := by
  rw [cexp_def]
  exact (φ.hasDerivAt_coe x).cexp.deriv

/-- `cexp 0 = 1`. -/
@[simp, grind =] lemma cexp_zero : cexp 0 = 1 := ext_apply fun _ ↦ by simp

/-- Multiplicativity `cexp (φ + ψ) = cexp φ * cexp ψ`. -/
lemma cexp_add (φ ψ : CircleC1ComplexMap) : cexp (φ + ψ) = cexp φ * cexp ψ :=
  ext_apply fun x ↦ by simp [Complex.exp_add]

/-- Pointwise nonvanishing of `cexp φ`. -/
lemma cexp_ne_zero (φ : CircleC1ComplexMap) (x : ℝ) : cexp φ x ≠ 0 := by
  rw [cexp_apply]; exact Complex.exp_ne_zero _

/-- Unit modulus of $e^{i t \eta(x)}$ for $t \in \mathbb{R}$ and real-valued
$\eta \in C^1(\mathbb{S}^1)$. -/
theorem cexp_ofReal_norm_apply (t : ℝ) (η : CircleC1VectorField) (x : ℝ) :
    ‖cexp ((Complex.I * t) • ofReal η) x‖ = 1 := by
  rw [cexp_apply, smul_apply, ofReal_apply, Complex.norm_exp]
  have hre : (Complex.I * (t : ℂ) * (η x : ℂ)).re = 0 := by simp [mul_assoc]
  rw [hre, Real.exp_zero]

/-- $C^1$-norm bound $\|e^{i t \eta}\|_1 \le 1 + |t|\,\|\eta\|_1$ for all $t \in \mathbb{R}$ and
$\eta \in C^1(\mathbb{S}^1)$. -/
theorem cexp_ofReal_norm_le (t : ℝ) (η : CircleC1VectorField) :
    ‖cexp ((Complex.I * t) • ofReal η)‖ ≤ 1 + |t| * ‖η‖ := by
  refine norm_le_of_bounds (fun x _ ↦ by rw [cexp_ofReal_norm_apply]) (fun x _ ↦ ?_)
  rw [deriv_cexp, norm_mul, ← cexp_apply, cexp_ofReal_norm_apply, one_mul,
    deriv_smul_apply, deriv_ofReal_apply, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (η.abs_deriv_le_norm x) (abs_nonneg t)

private lemma norm_cexp_I_mul_sub_one_le_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp (Complex.I * θ) - 1‖ ≤ θ := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * s) - 1
  let f' : ℝ → ℂ := fun s ↦ Complex.I * Complex.exp (Complex.I * s)
  have hf' : ∀ s ∈ Ico (0 : ℝ) θ, HasDerivWithinAt f (f' s) (Ici s) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul Complex.I
    have h := (hmul.cexp.sub_const (1 : ℂ)).hasDerivWithinAt (s := Ici s)
    simpa only [f, f', mul_comm (Complex.exp _)] using h
  have hf_cont : ContinuousOn f (Icc 0 θ) :=
    fun s _ ↦ ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).continuousWithinAt
  have hB : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id
  have hbd : ∀ s ∈ Ico (0 : ℝ) θ, ‖f' s‖ ≤ 1 := fun s _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    have hre : (Complex.I * (s : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  simpa only [f] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf' (by simp [f]) hB hbd
      ⟨hθ, le_rfl⟩

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1‖ ≤ |θ| := by
  rcases le_total 0 θ with hθ | hθ
  · simpa [abs_of_nonneg hθ] using norm_cexp_I_mul_sub_one_le_nonneg hθ
  · have hneg : 0 ≤ -θ := neg_nonneg.mpr hθ
    rw [← Complex.norm_conj, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, ← mul_neg, ← Complex.ofReal_neg, abs_of_nonpos hθ]
    exact norm_cexp_I_mul_sub_one_le_nonneg hneg

private lemma norm_cexp_I_mul_sub_one_sub_I_mul_le_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)‖ ≤ θ ^ 2 / 2 := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * s) - (1 + Complex.I * s)
  let f' : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * s) - 1)
  have hf' : ∀ s ∈ Ico (0 : ℝ) θ, HasDerivWithinAt f (f' s) (Ici s) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul Complex.I
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + Complex.I * (u : ℂ)) Complex.I s :=
      hmul.const_add (1 : ℂ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
        (Complex.I * Complex.exp (Complex.I * s)) s := by
      simpa [mul_comm] using hmul.cexp
    have h := (hexp.sub hlin).hasDerivWithinAt (s := Ici s)
    convert h using 1
    simp [f', mul_sub]
  have hf_cont : ContinuousOn f (Icc 0 θ) := by
    have hc : Continuous f := (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
    exact hc.continuousOn
  have hB : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := fun s ↦ by
    simpa using ((hasDerivAt_pow 2 s).div_const 2)
  have hbd : ∀ s ∈ Ico (0 : ℝ) θ, ‖f' s‖ ≤ s := fun s hs ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_cexp_I_mul_sub_one_le s).trans_eq (abs_of_nonneg hs.1)
  simpa only [f] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf' (by simp [f]) hB hbd
      ⟨hθ, le_rfl⟩

private lemma norm_cexp_I_mul_sub_one_sub_I_mul_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)‖ ≤ θ ^ 2 / 2 := by
  rcases le_total 0 θ with hθ | hθ
  · exact norm_cexp_I_mul_sub_one_sub_I_mul_le_nonneg hθ
  · have hneg : 0 ≤ -θ := neg_nonneg.mpr hθ
    rw [← Complex.norm_conj, map_sub, map_add, map_one, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul, ← mul_neg, ← Complex.ofReal_neg,
      ← neg_sq θ]
    exact norm_cexp_I_mul_sub_one_sub_I_mul_le_nonneg hneg

private lemma norm_cexp_I_mul_sub_quad_le_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - ((θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      θ ^ 3 / 6 := by
  let f : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * s) - (1 + Complex.I * s - ((s ^ 2 / 2 : ℝ) : ℂ))
  let f' : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * s) - (1 + Complex.I * s))
  have hf' : ∀ s ∈ Ico (0 : ℝ) θ, HasDerivWithinAt f (f' s) (Ici s) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul Complex.I
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
        (Complex.I * Complex.exp (Complex.I * s)) s := by
      simpa [mul_comm] using hmul.cexp
    have hsq : HasDerivAt (fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : ℂ)) (s : ℂ) s :=
      ((hasDerivAt_pow 2 s).div_const 2).ofReal_comp.congr_deriv (by simp)
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + Complex.I * (u : ℂ)) Complex.I s :=
      hmul.const_add (1 : ℂ)
    have h := (hexp.sub (hlin.sub hsq)).hasDerivWithinAt (s := Ici s)
    convert h using 1
    simp [f', mul_sub, mul_add, ← mul_assoc, Complex.I_mul_I]
    ring
  have hf_cont : ContinuousOn f (Icc 0 θ) := by
    have hq : Continuous (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)
    have hc : Continuous f := (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub hq)
    exact hc.continuousOn
  have hB : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s := fun s ↦ by
    convert (hasDerivAt_pow 3 s).div_const 6 using 1; ring
  have hbd : ∀ s ∈ Ico (0 : ℝ) θ, ‖f' s‖ ≤ s ^ 2 / 2 := fun s _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_cexp_I_mul_sub_one_sub_I_mul_le s
  simpa only [f] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf' (by simp [f]) hB hbd
      ⟨hθ, le_rfl⟩

private lemma norm_cexp_I_mul_sub_quad_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - ((θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |θ| ^ 3 / 6 := by
  rcases le_total 0 θ with hθ | hθ
  · simpa [abs_of_nonneg hθ] using norm_cexp_I_mul_sub_quad_le_nonneg hθ
  · have hneg : 0 ≤ -θ := neg_nonneg.mpr hθ
    rw [← Complex.norm_conj, map_sub, map_sub, map_add, map_one, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, ← mul_neg,
      ← Complex.ofReal_neg, ← neg_sq θ, abs_of_nonpos hθ]
    exact norm_cexp_I_mul_sub_quad_le_nonneg hneg

/-- Zeroth-order $C^1$ Taylor remainder bound:
$\|e^{i t \eta} - 1\|_1 \le |t|\,\|\eta\|_1$ for all $t \in \mathbb{R}$ and
$\eta \in C^1(\mathbb{S}^1)$. -/
theorem cexp_taylor_zero_bound (t : ℝ) (η : CircleC1VectorField) :
    ‖cexp ((Complex.I * t) • ofReal η) - 1‖ ≤ |t| * ‖η‖ := by
  set M₀ := sSup ((fun u : ℝ ↦ |η u|) '' Icc 0 1)
  set M₁ := sSup ((fun u : ℝ ↦ |deriv η u|) '' Icc 0 1)
  have hM₀ : ∀ x ∈ Icc (0 : ℝ) 1, |η x| ≤ M₀ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_coe.abs).bddAbove) ⟨x, hx, rfl⟩
  have hM₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv η x| ≤ M₁ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_deriv.abs).bddAbove) ⟨x, hx, rfl⟩
  have hbd := norm_le_of_bounds (φ := cexp ((Complex.I * t) • ofReal η) - 1)
    (A := |t| * M₀) (B := |t| * M₁)
    (fun x hx ↦ by
      rw [sub_apply, cexp_apply, one_apply, smul_apply, ofReal_apply,
        mul_assoc, ← Complex.ofReal_mul]
      refine (norm_cexp_I_mul_sub_one_le (t * η x)).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg t))
    (fun x hx ↦ by
      rw [deriv_sub_apply, deriv_one_apply, sub_zero, deriv_cexp, norm_mul,
        ← cexp_apply, cexp_ofReal_norm_apply, one_mul, deriv_smul_apply, deriv_ofReal_apply,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM₁ x hx) (abs_nonneg t))
  refine hbd.trans_eq ?_
  rw [CircleC1VectorField.norm_def, mul_add]

/-- First-order $C^1$ Taylor remainder bound:
$\|e^{i t \eta} - (1 + i t \eta)\|_1 \le \frac{1}{2} t^2 \|\eta\|_1^2$ for all
$t \in \mathbb{R}$ and $\eta \in C^1(\mathbb{S}^1)$. -/
theorem cexp_taylor_one_bound (t : ℝ) (η : CircleC1VectorField) :
    ‖cexp ((Complex.I * t) • ofReal η) - (1 + (Complex.I * t) • ofReal η)‖ ≤
      t ^ 2 * ‖η‖ ^ 2 / 2 := by
  set M₀ := sSup ((fun u : ℝ ↦ |η u|) '' Icc 0 1)
  set M₁ := sSup ((fun u : ℝ ↦ |deriv η u|) '' Icc 0 1)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (η 0)).trans
    (le_csSup ((isCompact_Icc.image η.continuous_coe.abs).bddAbove)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv η 0)).trans
    (le_csSup ((isCompact_Icc.image η.continuous_deriv.abs).bddAbove)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hM₀ : ∀ x ∈ Icc (0 : ℝ) 1, |η x| ≤ M₀ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_coe.abs).bddAbove) ⟨x, hx, rfl⟩
  have hM₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv η x| ≤ M₁ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_deriv.abs).bddAbove) ⟨x, hx, rfl⟩
  have hbd := norm_le_of_bounds
    (φ := cexp ((Complex.I * t) • ofReal η) - (1 + (Complex.I * t) • ofReal η))
    (A := t ^ 2 * M₀ ^ 2 / 2) (B := t ^ 2 * M₀ * M₁)
    (fun x hx ↦ by
      rw [sub_apply, add_apply, cexp_apply, one_apply, smul_apply, ofReal_apply,
        mul_assoc, ← Complex.ofReal_mul]
      refine (norm_cexp_I_mul_sub_one_sub_I_mul_le (t * η x)).trans ?_
      rw [mul_pow, ← sq_abs (η x)]
      have hsq : |η x| ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM₀ x hx) 2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) zero_le_two)
    (fun x hx ↦ by
      rw [deriv_sub_apply, deriv_add_apply, deriv_one_apply, zero_add, deriv_cexp,
        deriv_smul_apply, deriv_ofReal_apply, smul_apply, ofReal_apply]
      have hfac : Complex.exp (Complex.I * (t : ℂ) * (η x : ℂ)) *
            (Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ)) -
          Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ) =
          (Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) - 1) := by
        push_cast; ring
      rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hle : ‖Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) - 1‖ ≤ |t| * M₀ := by
        refine (norm_cexp_I_mul_sub_one_le (t * η x)).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg t)
      calc
        |t| * |deriv η x| * ‖Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) - 1‖
            ≤ |t| * M₁ * (|t| * M₀) := mul_le_mul
              (mul_le_mul_of_nonneg_left (hM₁ x hx) (abs_nonneg t)) hle (norm_nonneg _)
              (mul_nonneg (abs_nonneg t) hM₁_nn)
        _ = t ^ 2 * M₀ * M₁ := by rw [← sq_abs t]; ring)
  refine hbd.trans ?_
  rw [CircleC1VectorField.norm_def]
  change t ^ 2 * M₀ ^ 2 / 2 + t ^ 2 * M₀ * M₁ ≤ t ^ 2 * (M₀ + M₁) ^ 2 / 2
  nlinarith [sq_nonneg t, sq_nonneg M₁]

/-- Second-order $C^1$ Taylor remainder bound:
$\|e^{i t \eta} - (1 + i t \eta - \frac{t^2}{2}\eta^2)\|_1 \le \frac{1}{6}|t|^3\|\eta\|_1^3$
for all $t \in \mathbb{R}$ and $\eta \in C^1(\mathbb{S}^1)$. -/
theorem cexp_taylor_two_bound (t : ℝ) (η : CircleC1VectorField) :
    ‖cexp ((Complex.I * t) • ofReal η) -
        (1 + (Complex.I * t) • ofReal η - ((t ^ 2 / 2 : ℂ) • ofReal η ^ 2))‖ ≤
      |t| ^ 3 * ‖η‖ ^ 3 / 6 := by
  set M₀ := sSup ((fun u : ℝ ↦ |η u|) '' Icc 0 1)
  set M₁ := sSup ((fun u : ℝ ↦ |deriv η u|) '' Icc 0 1)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (η 0)).trans
    (le_csSup ((isCompact_Icc.image η.continuous_coe.abs).bddAbove)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv η 0)).trans
    (le_csSup ((isCompact_Icc.image η.continuous_deriv.abs).bddAbove)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hM₀ : ∀ x ∈ Icc (0 : ℝ) 1, |η x| ≤ M₀ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_coe.abs).bddAbove) ⟨x, hx, rfl⟩
  have hM₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv η x| ≤ M₁ := fun x hx ↦
    le_csSup ((isCompact_Icc.image η.continuous_deriv.abs).bddAbove) ⟨x, hx, rfl⟩
  have hbd := norm_le_of_bounds
    (φ := cexp ((Complex.I * t) • ofReal η) -
      (1 + (Complex.I * t) • ofReal η - ((t ^ 2 / 2 : ℂ) • ofReal η ^ 2)))
    (A := |t| ^ 3 * M₀ ^ 3 / 6) (B := |t| ^ 3 * M₀ ^ 2 * M₁ / 2)
    (fun x hx ↦ by
      rw [sub_apply, sub_apply, add_apply, cexp_apply, one_apply, smul_apply, smul_apply,
        pow_apply, ofReal_apply]
      have harg : Complex.I * (t : ℂ) * (η x : ℂ) = Complex.I * ((t * η x : ℝ) : ℂ) := by
        push_cast; ring
      have hq : ((t : ℂ) ^ 2 / 2) * (η x : ℂ) ^ 2 = (((t * η x) ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, hq]
      refine (norm_cexp_I_mul_sub_quad_le (t * η x)).trans ?_
      rw [abs_mul, mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM₀ x hx) 3) (by positivity))
        (by norm_num))
    (fun x hx ↦ by
      rw [deriv_sub_apply, deriv_sub_apply, deriv_add_apply, deriv_one_apply, zero_add,
        deriv_cexp, deriv_smul_apply, deriv_smul_apply, deriv_pow_apply, deriv_ofReal_apply,
        smul_apply, ofReal_apply]
      have hfac : Complex.exp (Complex.I * (t : ℂ) * (η x : ℂ)) *
            (Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ)) -
          (Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ) -
            ((t : ℂ) ^ 2 / 2) *
              ((2 : ℕ) * (η x : ℂ) ^ (2 - 1) * ((deriv η x : ℝ) : ℂ))) =
          (Complex.I * (t : ℂ) * ((deriv η x : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) -
              (1 + Complex.I * ((t * η x : ℝ) : ℂ))) := by
        rw [show (2 - 1 : ℕ) = 1 from rfl]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hle : ‖Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) -
            (1 + Complex.I * ((t * η x : ℝ) : ℂ))‖ ≤ t ^ 2 * M₀ ^ 2 / 2 := by
        refine (norm_cexp_I_mul_sub_one_sub_I_mul_le (t * η x)).trans ?_
        rw [mul_pow, ← sq_abs (η x)]
        have hsq : |η x| ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM₀ x hx) 2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) zero_le_two
      calc
        |t| * |deriv η x| * ‖Complex.exp (Complex.I * ((t * η x : ℝ) : ℂ)) -
              (1 + Complex.I * ((t * η x : ℝ) : ℂ))‖
            ≤ |t| * M₁ * (t ^ 2 * M₀ ^ 2 / 2) := mul_le_mul
              (mul_le_mul_of_nonneg_left (hM₁ x hx) (abs_nonneg t)) hle (norm_nonneg _)
              (mul_nonneg (abs_nonneg t) hM₁_nn)
        _ = |t| ^ 3 * M₀ ^ 2 * M₁ / 2 := by rw [← sq_abs t]; ring)
  refine hbd.trans ?_
  rw [CircleC1VectorField.norm_def]
  change |t| ^ 3 * M₀ ^ 3 / 6 + |t| ^ 3 * M₀ ^ 2 * M₁ / 2 ≤ |t| ^ 3 * (M₀ + M₁) ^ 3 / 6
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have hpoly : M₀ ^ 3 / 6 + M₀ ^ 2 * M₁ / 2 ≤ (M₀ + M₁) ^ 3 / 6 := by
    nlinarith [sq_nonneg M₀, sq_nonneg M₁, mul_nonneg hM₀_nn (sq_nonneg M₁), pow_nonneg hM₁_nn 3]
  calc
    |t| ^ 3 * M₀ ^ 3 / 6 + |t| ^ 3 * M₀ ^ 2 * M₁ / 2
        = |t| ^ 3 * (M₀ ^ 3 / 6 + M₀ ^ 2 * M₁ / 2) := by ring
    _ ≤ |t| ^ 3 * ((M₀ + M₁) ^ 3 / 6) := mul_le_mul_of_nonneg_left hpoly ht3
    _ = |t| ^ 3 * (M₀ + M₁) ^ 3 / 6 := by ring

/-! ### Multiplicative Inversion on Nowhere-Vanishing Maps -/

/-- Pointwise reciprocal $\varphi^{-1}$ in $C^1(\mathbb{S}^1, \mathbb{C})$ for a
nowhere-vanishing map $\varphi$. -/
noncomputable def inv (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) : CircleC1ComplexMap where
  toFun x := (φ x)⁻¹
  periodic x := by dsimp only; rw [φ.map_add_one x]
  contDiff := φ.contDiff.inv hφ

/-- Definitional equality for `CircleC1ComplexMap.inv`. -/
lemma inv_def (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) :
    ⇑(φ.inv hφ) = fun x : ℝ ↦ (φ x)⁻¹ := by
  ext x; rw [inv]; rfl

/-- Pointwise evaluation of `CircleC1ComplexMap.inv`. -/
@[simp, grind =] lemma inv_apply (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) (x : ℝ) :
    φ.inv hφ x = (φ x)⁻¹ := by
  rw [inv_def]

/-- Pointwise derivative of `CircleC1ComplexMap.inv`. -/
lemma deriv_inv_apply (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) (x : ℝ) :
    deriv (φ.inv hφ) x = -deriv φ x / φ x ^ 2 := by
  rw [inv_def]
  exact ((φ.hasDerivAt_coe x).inv (hφ x)).deriv

/-- Right inverse identity `φ * φ.inv hφ = 1`. -/
@[simp, grind =] lemma mul_inv_cancel (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) :
    φ * φ.inv hφ = 1 :=
  ext_apply fun x ↦ by simp [_root_.mul_inv_cancel₀ (hφ x)]

/-- Left inverse identity `φ.inv hφ * φ = 1`. -/
@[simp, grind =] lemma inv_mul_cancel (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) :
    φ.inv hφ * φ = 1 :=
  ext_apply fun x ↦ by simp [_root_.inv_mul_cancel₀ (hφ x)]

/-- Reciprocal of a nonzero constant map `const c`. -/
lemma inv_const {c : ℂ} (hc : c ≠ 0) :
    (const c).inv (fun x ↦ by rw [const_apply]; exact hc) = const c⁻¹ :=
  ext_apply fun _ ↦ by simp

/-- Difference of reciprocals identity
$\varphi^{-1} - \psi^{-1} = (\psi - \varphi) \varphi^{-1} \psi^{-1}$. -/
lemma inv_sub_inv (φ ψ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) (hψ : ∀ x : ℝ, ψ x ≠ 0) :
    φ.inv hφ - ψ.inv hψ = (ψ - φ) * (φ.inv hφ * ψ.inv hψ) :=
  ext_apply fun x ↦ by
    simp only [sub_apply, mul_apply, inv_apply]
    field_simp [hφ x, hψ x]

/-- $C^1$-norm bound on `φ.inv hφ` when `0 < c ≤ ‖φ x‖` on `[0, 1]`. -/
theorem norm_inv_le (φ : CircleC1ComplexMap) (hφ : ∀ x : ℝ, φ x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ ‖φ x‖) :
    ‖φ.inv hφ‖ ≤ 1 / c + ‖φ‖ / c ^ 2 := by
  refine norm_le_of_bounds (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [inv_apply, norm_inv, one_div]
    exact inv_anti₀ hc (hbd x hx)
  · rw [deriv_inv_apply, norm_div, norm_neg, norm_pow]
    exact div_le_div₀ (norm_nonneg _) (φ.norm_deriv_le_norm x) (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le (hbd x hx) 2)

/-! ### Non-Vacuity Witnesses -/

/-- Complexification $x \mapsto \sin(2\pi x)$ of the sinusoidal circle vector field. -/
noncomputable def sinTwoPiC : CircleC1ComplexMap := ofReal CircleC1VectorField.sinTwoPi

/-- Definitional equality for `CircleC1ComplexMap.sinTwoPiC`. -/
lemma sinTwoPiC_def : sinTwoPiC = ofReal CircleC1VectorField.sinTwoPi := by
  rw [sinTwoPiC]

/-- Pointwise evaluation of `CircleC1ComplexMap.sinTwoPiC`. -/
@[simp, grind =] lemma sinTwoPiC_apply (x : ℝ) :
    sinTwoPiC x = (Real.sin (2 * Real.pi * x) : ℂ) := by
  rw [sinTwoPiC_def, ofReal_apply, CircleC1VectorField.sinTwoPi_apply]

/-- `sinTwoPiC` is nonzero in `CircleC1ComplexMap`. -/
theorem sinTwoPiC_ne_zero : sinTwoPiC ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (1 / 4)
  rw [sinTwoPiC_apply, zero_apply,
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Complex.ofReal_one] at h1
  exact one_ne_zero h1

/-- The $C^1$-norm of `sinTwoPiC` is nonzero. -/
theorem norm_sinTwoPiC_ne_zero : ‖sinTwoPiC‖ ≠ 0 := norm_ne_zero_iff.mpr sinTwoPiC_ne_zero

/-- `sinTwoPiC` is distinct from every constant map `const c`. -/
theorem sinTwoPiC_ne_const (c : ℂ) : sinTwoPiC ≠ const c := fun h ↦ by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h (1 / 4)
  simp only [sinTwoPiC_apply, const_apply, mul_zero, Real.sin_zero, Complex.ofReal_zero] at h0
  rw [sinTwoPiC_apply, const_apply,
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Complex.ofReal_one] at h1
  exact zero_ne_one (h0.trans h1.symm)

/-- Non-vacuity $C^1$-norm witness for `cexp ((Complex.I * t) • sinTwoPiC)`. -/
theorem cexp_sinTwoPiC_norm_le (t : ℝ) :
    ‖cexp ((Complex.I * t) • sinTwoPiC)‖ ≤ 1 + |t| * ‖sinTwoPiC‖ := by
  simpa [sinTwoPiC_def, norm_ofReal] using cexp_ofReal_norm_le t CircleC1VectorField.sinTwoPi

/-- Non-vacuity Taylor remainder witness for `cexp ((Complex.I * t) • sinTwoPiC) - 1`. -/
theorem cexp_sinTwoPiC_taylor_zero_bound (t : ℝ) :
    ‖cexp ((Complex.I * t) • sinTwoPiC) - 1‖ ≤ |t| * ‖sinTwoPiC‖ := by
  simpa [sinTwoPiC_def, norm_ofReal] using cexp_taylor_zero_bound t CircleC1VectorField.sinTwoPi

end CircleC1ComplexMap

namespace CircleC1VectorField

/-- Pointwise multiplication of two real circle vector fields in `CircleC1VectorField`. -/
def mul (f g : CircleC1VectorField) : CircleC1VectorField where
  toFun x := f x * g x
  periodic := f.periodic.mul g.periodic
  contDiff := f.contDiff.mul g.contDiff

/-- Definitional equality for `CircleC1VectorField.mul`. -/
lemma mul_def (f g : CircleC1VectorField) : ⇑(f.mul g) = fun x : ℝ ↦ f x * g x := by
  ext x; rw [mul]; rfl

/-- Pointwise evaluation of `CircleC1VectorField.mul`. -/
@[simp, grind =] lemma mul_apply (f g : CircleC1VectorField) (x : ℝ) :
    f.mul g x = f x * g x := by
  rw [mul_def]

/-- Pointwise product rule for `deriv (f.mul g)`. -/
lemma deriv_mul_apply (f g : CircleC1VectorField) (x : ℝ) :
    deriv (f.mul g) x = deriv f x * g x + f x * deriv g x := by
  rw [mul_def]
  exact ((f.hasDerivAt_coe x).mul (g.hasDerivAt_coe x)).deriv

/-- Compatibility of `CircleC1VectorField.mul` with `CircleC1ComplexMap.ofReal`. -/
theorem ofReal_mul (f g : CircleC1VectorField) :
    CircleC1ComplexMap.ofReal (f.mul g) =
      CircleC1ComplexMap.ofReal f * CircleC1ComplexMap.ofReal g :=
  CircleC1ComplexMap.ext_apply fun x ↦ by simp [Complex.ofReal_mul]

/-- Submultiplicativity of the $C^1$-norm for `CircleC1VectorField.mul`. -/
theorem norm_mul_le (f g : CircleC1VectorField) : ‖f.mul g‖ ≤ ‖f‖ * ‖g‖ := by
  simpa only [← CircleC1ComplexMap.norm_ofReal, ofReal_mul] using
    _root_.norm_mul_le (CircleC1ComplexMap.ofReal f) (CircleC1ComplexMap.ofReal g)

/-- Pointwise reciprocal $f^{-1}$ in `CircleC1VectorField` for a nowhere-vanishing real circle
vector field $f$. -/
noncomputable def inv (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) : CircleC1VectorField where
  toFun x := (f x)⁻¹
  periodic x := by dsimp only; rw [f.map_add_one x]
  contDiff := f.contDiff.inv hf

/-- Definitional equality for `CircleC1VectorField.inv`. -/
lemma inv_def (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) :
    ⇑(f.inv hf) = fun x : ℝ ↦ (f x)⁻¹ := by
  ext x; rw [inv]; rfl

/-- Pointwise evaluation of `CircleC1VectorField.inv`. -/
@[simp, grind =] lemma inv_apply (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) (x : ℝ) :
    f.inv hf x = (f x)⁻¹ := by
  rw [inv_def]

/-- Pointwise derivative of `CircleC1VectorField.inv`. -/
lemma deriv_inv_apply (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) (x : ℝ) :
    deriv (f.inv hf) x = -deriv f x / f x ^ 2 := by
  rw [inv_def]
  exact ((f.hasDerivAt_coe x).inv (hf x)).deriv

/-- Right inverse identity `f.mul (f.inv hf) = const 1`. -/
@[simp, grind =] lemma mul_inv_cancel (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) :
    f.mul (f.inv hf) = const 1 := by
  ext x; simp [_root_.mul_inv_cancel₀ (hf x)]

/-- Left inverse identity `(f.inv hf).mul f = const 1`. -/
@[simp, grind =] lemma inv_mul_cancel (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) :
    (f.inv hf).mul f = const 1 := by
  ext x; simp [_root_.inv_mul_cancel₀ (hf x)]

/-- Compatibility of `CircleC1VectorField.inv` with `CircleC1ComplexMap.ofReal`. -/
theorem ofReal_inv (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) :
    CircleC1ComplexMap.ofReal (f.inv hf) =
      (CircleC1ComplexMap.ofReal f).inv (fun x ↦ by
        rw [CircleC1ComplexMap.ofReal_apply]
        exact Complex.ofReal_ne_zero.mpr (hf x)) :=
  CircleC1ComplexMap.ext_apply fun x ↦ by simp [Complex.ofReal_inv]

/-- $C^1$-norm bound on `f.inv hf` when `0 < c ≤ |f x|` on `[0, 1]`. -/
theorem norm_inv_le (f : CircleC1VectorField) (hf : ∀ x : ℝ, f x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ |f x|) :
    ‖f.inv hf‖ ≤ 1 / c + ‖f‖ / c ^ 2 := by
  simpa only [← CircleC1ComplexMap.norm_ofReal, ofReal_inv] using
    CircleC1ComplexMap.norm_inv_le (CircleC1ComplexMap.ofReal f)
      (fun x ↦ by rw [CircleC1ComplexMap.ofReal_apply]; exact Complex.ofReal_ne_zero.mpr (hf x)) hc
      (fun x hx ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hbd x hx)

end CircleC1VectorField

end
