module

public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Three-Parameter Generalized Quaternion Algebras

This module develops Şentürk and Ünal's three-parameter generalized quaternion algebra
`ThreeParamQuaternion R c₁ c₂ c₃` (`ℍ₃[R,c₁,c₂,c₃]`) over an arbitrary commutative ring `R` with
arbitrary scalar parameters `c₁ c₂ c₃ : R`, building on `Mathlib`, `TauCeti`, and
`PaperLib.Algebra.Quaternion.SplitQuaternion`:

1. **Module, ring, star-ring, and algebra structure**: four-coordinate structure `⟨re, im₁, im₂,
   im₃⟩`, tuple/product equivalences `equivProd` and `equivTuple`, scalar coercion `coe`, pure part
   `im`, basis units `e₁`, `e₂`, `e₃`, associative ring multiplication, quaternion conjugation
   `star`, `StarRing` and `Algebra R` instances, complete `@[simp, grind =]` coordinate and basis
   multiplication rules, and rank-`4` free module basis `basisOneE`.
2. **Reduced trace, norm quadratic form, Cayley–Hamilton identity, and units**: bundled linear
   reduced trace `reducedTrace` (`2 * q.re`), diagonal reduced norm `normForm`
   (`q.re ^ 2 + c₁ * c₂ * q.im₁ ^ 2 + c₁ * c₃ * q.im₂ ^ 2 + c₂ * c₃ * q.im₃ ^ 2`), conjugate norm
   identities `mul_star_self` and `star_mul_self`, multiplicativity `normForm_mul` and
   `normFormMonoidHom`, characteristic-free quadratic Cayley–Hamilton identity
   `sq_sub_reducedTrace_smul_add_normForm`, and unit criterion `isUnit_iff_isUnit_normForm`.
3. **Universal ternary even Clifford algebra isomorphism**: without any invertibility or
   characteristic assumptions on `R` or `c₁, c₂, c₃`, `evenCliffordEquiv` establishes a canonical
   `R`-algebra isomorphism `ℍ₃[R,c₁,c₂,c₃] ≃ₐ[R] CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃)`
   where `ternaryQuadForm c₁ c₂ c₃ = QuadraticMap.weightedSumSquares R ![-c₃, -c₂, -c₁]`,
   intertwining `star` with `CliffordAlgebra.reverseEven` (`evenCliffordEquiv_star`).
4. **Quaternion specializations**: star-preserving `R`-algebra isomorphisms
   `toQuaternionAlgebraEquiv` (`ℍ₃[R,1,c₂,c₃] ≃ₐ[R] QuaternionAlgebra R (-c₂) 0 (-c₃)`),
   `toHamiltonEquiv` (`ℍ₃[R,1,1,1] ≃ₐ[R] ℍ[R]`), `toSplitQuaternionEquiv`
   (`ℍ₃[R,1,1,-1] ≃ₐ[R] SplitQuaternion R`), `semiQuaternionEquiv`
   (`ℍ₃[R,1,1,0] ≃ₐ[R] QuaternionAlgebra R (-1) 0 0`), and `splitSemiQuaternionEquiv`
   (`ℍ₃[R,1,-1,0] ≃ₐ[R] QuaternionAlgebra R 1 0 0`).
5. **Product topology, summability, and parameter-regime benchmarks**: induced product topology,
   `IsTopologicalRing`, `ContinuousSMul`, `ContinuousStar`, `continuousLinearEquivTuple`,
   coordinatewise `hasSum_iff`, `summable_iff`, and `@[simp]` `tsum` coordinate projections, plus
   the exact commutativity criterion `mul_comm_iff`, degenerate Grassmann witness on `ℍ₃[ℤ,0,0,1]`,
   zero-divisor witness on `ℍ₃[ℤ,1,1,-1]`, and positive-parameter real division-algebra anisotropy
   `normForm_eq_zero_iff_of_pos` and `isUnit_iff_ne_zero_of_pos`.

## Main declarations

* `ThreeParamQuaternion`, `ℍ₃[R,c₁,c₂,c₃]`: three-parameter generalized quaternion algebra over `R`.
* `ThreeParamQuaternion.e₁`, `ThreeParamQuaternion.e₂`, `ThreeParamQuaternion.e₃`,
  `ThreeParamQuaternion.coe`, `ThreeParamQuaternion.im`, `ThreeParamQuaternion.linearEquivTuple`,
  `ThreeParamQuaternion.basisOneE`, `ThreeParamQuaternion.finrank_eq_four`.
* `ThreeParamQuaternion.reducedTrace`, `ThreeParamQuaternion.normForm`,
  `ThreeParamQuaternion.normFormMonoidHom`, `ThreeParamQuaternion.mul_star_self`,
  `ThreeParamQuaternion.star_mul_self`,
  `ThreeParamQuaternion.sq_sub_reducedTrace_smul_add_normForm`,
  `ThreeParamQuaternion.isUnit_iff_isUnit_normForm`.
* `ThreeParamQuaternion.ternaryQuadForm`, `ThreeParamQuaternion.evenCliffordEquiv`,
  `ThreeParamQuaternion.evenCliffordEquiv_star`.
* `ThreeParamQuaternion.toQuaternionAlgebraEquiv`, `ThreeParamQuaternion.toHamiltonEquiv`,
  `ThreeParamQuaternion.toSplitQuaternionEquiv`, `ThreeParamQuaternion.semiQuaternionEquiv`,
  `ThreeParamQuaternion.splitSemiQuaternionEquiv`.
* `ThreeParamQuaternion.continuousLinearEquivTuple`, `ThreeParamQuaternion.hasSum_iff`,
  `ThreeParamQuaternion.summable_iff`, `ThreeParamQuaternion.tsum_re`,
  `ThreeParamQuaternion.tsum_im₁`, `ThreeParamQuaternion.tsum_im₂`,
  `ThreeParamQuaternion.tsum_im₃`.
* `ThreeParamQuaternion.mul_comm_iff`, `ThreeParamQuaternion.exists_mul_comm_ne_of_ne_zero`,
  `ThreeParamQuaternion.normForm_eq_zero_iff_of_pos`,
  `ThreeParamQuaternion.isUnit_iff_ne_zero_of_pos`.

## References

* Gamaliel Morales, *Third-order Jacobsthal $3$-Parameter Generalized Quaternions*,
  arXiv:2504.03646 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped Quaternion

/-- Three-parameter generalized quaternion algebra `ℍ₃[R,c₁,c₂,c₃]` over a ring `R` with scalar
parameters `c₁, c₂, c₃ : R`, whose imaginary generators `e₁, e₂, e₃` satisfy
`e₁ ^ 2 = -c₁ * c₂`, `e₂ ^ 2 = -c₁ * c₃`, `e₃ ^ 2 = -c₂ * c₃`, `e₁ * e₂ = -e₂ * e₁ = c₁ • e₃`,
`e₃ * e₁ = -e₁ * e₃ = c₂ • e₂`, and `e₂ * e₃ = -e₃ * e₂ = c₃ • e₁`. -/
@[ext]
structure ThreeParamQuaternion (R : Type*) (c₁ c₂ c₃ : R) where
  /-- Scalar (real) coordinate `q₀`. -/
  re : R
  /-- First imaginary coordinate `q₁` along `e₁`. -/
  im₁ : R
  /-- Second imaginary coordinate `q₂` along `e₂`. -/
  im₂ : R
  /-- Third imaginary coordinate `q₃` along `e₃`. -/
  im₃ : R

@[inherit_doc]
scoped[PaperLib.ThreeParamQuaternion] notation "ℍ₃[" R "," c₁ "," c₂ "," c₃ "]" =>
  PaperLib.ThreeParamQuaternion R c₁ c₂ c₃

namespace ThreeParamQuaternion

open scoped PaperLib.ThreeParamQuaternion

/-! ### 1. Equivalences, scalar coercion, basis units, and ring/star/algebra structure -/

section BasicDefs

/-- Equivalence between `ℍ₃[R,c₁,c₂,c₃]` and `R × R × R × R`. -/
@[expose, simps]
def equivProd {R : Type*} (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] ≃ R × R × R × R where
  toFun q := ⟨q.re, q.im₁, q.im₂, q.im₃⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `ℍ₃[R,c₁,c₂,c₃]` and `Fin 4 → R`. -/
@[expose, simps symm_apply]
def equivTuple {R : Type*} (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] ≃ (Fin 4 → R) where
  toFun q := ![q.re, q.im₁, q.im₂, q.im₃]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨_, _ | _ | _ | _ | _ | ⟨⟩⟩ <;> rfl

@[simp, grind =]
theorem equivTuple_apply {R : Type*} (c₁ c₂ c₃ : R) (q : ℍ₃[R,c₁,c₂,c₃]) :
    equivTuple c₁ c₂ c₃ q = ![q.re, q.im₁, q.im₂, q.im₃] := by rfl

@[simp]
theorem mk_eta {R : Type*} {c₁ c₂ c₃ : R} (q : ℍ₃[R,c₁,c₂,c₃]) :
    (⟨q.re, q.im₁, q.im₂, q.im₃⟩ : ℍ₃[R,c₁,c₂,c₃]) = q := by rfl

instance instSubsingleton {R : Type*} {c₁ c₂ c₃ : R} [Subsingleton R] :
    Subsingleton ℍ₃[R,c₁,c₂,c₃] :=
  (equivTuple c₁ c₂ c₃).subsingleton

instance instNontrivial {R : Type*} {c₁ c₂ c₃ : R} [Nontrivial R] :
    Nontrivial ℍ₃[R,c₁,c₂,c₃] :=
  (equivTuple c₁ c₂ c₃).surjective.nontrivial

instance instDecidableEq {R : Type*} {c₁ c₂ c₃ : R} [DecidableEq R] :
    DecidableEq ℍ₃[R,c₁,c₂,c₃] :=
  (equivProd c₁ c₂ c₃).injective.decidableEq

end BasicDefs

section ZeroOne

variable {R : Type*} {c₁ c₂ c₃ : R}

section Zero

variable [Zero R]

/-- Scalar coercion `R → ℍ₃[R,c₁,c₂,c₃]` sending `x` to `⟨x, 0, 0, 0⟩`. -/
@[expose, coe]
def coe (x : R) : ℍ₃[R,c₁,c₂,c₃] := ⟨x, 0, 0, 0⟩

instance instCoe : Coe R ℍ₃[R,c₁,c₂,c₃] := ⟨coe⟩

theorem coe_def (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]) = ⟨x, 0, 0, 0⟩ := by rfl

@[simp, norm_cast, grind =] theorem re_coe (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]).re = x := by rfl

@[simp, norm_cast, grind =] theorem im₁_coe (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₂_coe (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₃_coe (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

theorem coe_injective : Function.Injective (coe : R → ℍ₃[R,c₁,c₂,c₃]) := fun _ _ h ↦ congrArg re h

@[simp]
theorem coe_inj {x y : R} : (x : ℍ₃[R,c₁,c₂,c₃]) = y ↔ x = y := coe_injective.eq_iff

/-- The pure (imaginary) part `⟨0, q.im₁, q.im₂, q.im₃⟩` of `q : ℍ₃[R,c₁,c₂,c₃]`. -/
def im (q : ℍ₃[R,c₁,c₂,c₃]) : ℍ₃[R,c₁,c₂,c₃] := ⟨0, q.im₁, q.im₂, q.im₃⟩

theorem im_def (q : ℍ₃[R,c₁,c₂,c₃]) : q.im = ⟨0, q.im₁, q.im₂, q.im₃⟩ := by rfl

@[simp, grind =] theorem re_im (q : ℍ₃[R,c₁,c₂,c₃]) : q.im.re = 0 := by rfl

@[simp, grind =] theorem im₁_im (q : ℍ₃[R,c₁,c₂,c₃]) : q.im.im₁ = q.im₁ := by rfl

@[simp, grind =] theorem im₂_im (q : ℍ₃[R,c₁,c₂,c₃]) : q.im.im₂ = q.im₂ := by rfl

@[simp, grind =] theorem im₃_im (q : ℍ₃[R,c₁,c₂,c₃]) : q.im.im₃ = q.im₃ := by rfl

@[simp, grind =] theorem im_idem (q : ℍ₃[R,c₁,c₂,c₃]) : q.im.im = q.im := by rfl

@[simp, norm_cast] theorem im_coe (x : R) : (x : ℍ₃[R,c₁,c₂,c₃]).im = ⟨0, 0, 0, 0⟩ := by rfl

instance instZero : Zero ℍ₃[R,c₁,c₂,c₃] := ⟨⟨0, 0, 0, 0⟩⟩

instance instInhabited : Inhabited ℍ₃[R,c₁,c₂,c₃] := ⟨0⟩

@[simp, grind =] theorem re_zero : (0 : ℍ₃[R,c₁,c₂,c₃]).re = 0 := by rfl

@[simp, grind =] theorem im₁_zero : (0 : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, grind =] theorem im₂_zero : (0 : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, grind =] theorem im₃_zero : (0 : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[simp] theorem im_zero : (0 : ℍ₃[R,c₁,c₂,c₃]).im = 0 := by rfl

@[simp, norm_cast] theorem coe_zero : ((0 : R) : ℍ₃[R,c₁,c₂,c₃]) = 0 := by rfl

end Zero

section OneAndBasis

variable [Zero R] [One R]

instance instOne : One ℍ₃[R,c₁,c₂,c₃] := ⟨⟨1, 0, 0, 0⟩⟩

@[simp, grind =] theorem re_one : (1 : ℍ₃[R,c₁,c₂,c₃]).re = 1 := by rfl

@[simp, grind =] theorem im₁_one : (1 : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, grind =] theorem im₂_one : (1 : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, grind =] theorem im₃_one : (1 : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[simp] theorem im_one : (1 : ℍ₃[R,c₁,c₂,c₃]).im = 0 := by rfl

@[simp, norm_cast] theorem coe_one : ((1 : R) : ℍ₃[R,c₁,c₂,c₃]) = 1 := by rfl

/-- First imaginary basis unit `e₁ = ⟨0, 1, 0, 0⟩` of `ℍ₃[R,c₁,c₂,c₃]`. -/
def e₁ : ℍ₃[R,c₁,c₂,c₃] := ⟨0, 1, 0, 0⟩

/-- Second imaginary basis unit `e₂ = ⟨0, 0, 1, 0⟩` of `ℍ₃[R,c₁,c₂,c₃]`. -/
def e₂ : ℍ₃[R,c₁,c₂,c₃] := ⟨0, 0, 1, 0⟩

/-- Third imaginary basis unit `e₃ = ⟨0, 0, 0, 1⟩` of `ℍ₃[R,c₁,c₂,c₃]`. -/
def e₃ : ℍ₃[R,c₁,c₂,c₃] := ⟨0, 0, 0, 1⟩

theorem e₁_def : (e₁ : ℍ₃[R,c₁,c₂,c₃]) = ⟨0, 1, 0, 0⟩ := by rfl

theorem e₂_def : (e₂ : ℍ₃[R,c₁,c₂,c₃]) = ⟨0, 0, 1, 0⟩ := by rfl

theorem e₃_def : (e₃ : ℍ₃[R,c₁,c₂,c₃]) = ⟨0, 0, 0, 1⟩ := by rfl

@[simp, grind =] theorem re_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]).re = 0 := by rfl

@[simp, grind =] theorem im₁_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]).im₁ = 1 := by rfl

@[simp, grind =] theorem im₂_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, grind =] theorem im₃_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[simp, grind =] theorem re_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]).re = 0 := by rfl

@[simp, grind =] theorem im₁_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, grind =] theorem im₂_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]).im₂ = 1 := by rfl

@[simp, grind =] theorem im₃_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[simp, grind =] theorem re_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]).re = 0 := by rfl

@[simp, grind =] theorem im₁_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, grind =] theorem im₂_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, grind =] theorem im₃_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]).im₃ = 1 := by rfl

@[simp] theorem im_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]).im = e₁ := by rfl

@[simp] theorem im_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]).im = e₂ := by rfl

@[simp] theorem im_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]).im = e₃ := by rfl

end OneAndBasis

end ZeroOne

section AddGroupAndSMul

variable {S T R : Type*} {c₁ c₂ c₃ : R}

instance instAdd [Add R] : Add ℍ₃[R,c₁,c₂,c₃] where
  add a b := ⟨a.re + b.re, a.im₁ + b.im₁, a.im₂ + b.im₂, a.im₃ + b.im₃⟩

@[simp, grind =] theorem re_add [Add R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a + b).re = a.re + b.re := rfl

@[simp, grind =] theorem im₁_add [Add R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a + b).im₁ = a.im₁ + b.im₁ := rfl

@[simp, grind =] theorem im₂_add [Add R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a + b).im₂ = a.im₂ + b.im₂ := rfl

@[simp, grind =] theorem im₃_add [Add R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a + b).im₃ = a.im₃ + b.im₃ := rfl

/-- Additive equivalence between `ℍ₃[R,c₁,c₂,c₃]` and `Fin 4 → R`. -/
@[expose]
def addEquivTuple [Add R] (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] ≃+ (Fin 4 → R) where
  __ := equivTuple c₁ c₂ c₃
  map_add' _ _ := by ext i; fin_cases i <;> rfl

@[simp]
theorem coe_addEquivTuple [Add R] (c₁ c₂ c₃ : R) :
    ⇑(addEquivTuple c₁ c₂ c₃) = equivTuple c₁ c₂ c₃ := by rfl

@[simp]
theorem coe_symm_addEquivTuple [Add R] (c₁ c₂ c₃ : R) :
    ⇑(addEquivTuple c₁ c₂ c₃).symm = (equivTuple c₁ c₂ c₃).symm := by rfl

/-- Additive equivalence between `ℍ₃[R,c₁,c₂,c₃]` and `R × R × R × R`. -/
@[expose]
def addEquivProd [Add R] (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] ≃+ R × R × R × R where
  __ := equivProd c₁ c₂ c₃
  map_add' _ _ := by rfl

instance instNeg [Neg R] : Neg ℍ₃[R,c₁,c₂,c₃] where
  neg a := ⟨-a.re, -a.im₁, -a.im₂, -a.im₃⟩

@[simp, grind =] theorem re_neg [Neg R] (a : ℍ₃[R,c₁,c₂,c₃]) : (-a).re = -a.re := by rfl

@[simp, grind =] theorem im₁_neg [Neg R] (a : ℍ₃[R,c₁,c₂,c₃]) : (-a).im₁ = -a.im₁ := by rfl

@[simp, grind =] theorem im₂_neg [Neg R] (a : ℍ₃[R,c₁,c₂,c₃]) : (-a).im₂ = -a.im₂ := by rfl

@[simp, grind =] theorem im₃_neg [Neg R] (a : ℍ₃[R,c₁,c₂,c₃]) : (-a).im₃ = -a.im₃ := by rfl

instance instSub [Sub R] : Sub ℍ₃[R,c₁,c₂,c₃] where
  sub a b := ⟨a.re - b.re, a.im₁ - b.im₁, a.im₂ - b.im₂, a.im₃ - b.im₃⟩

@[simp, grind =] theorem re_sub [Sub R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a - b).re = a.re - b.re := rfl

@[simp, grind =] theorem im₁_sub [Sub R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a - b).im₁ = a.im₁ - b.im₁ := rfl

@[simp, grind =] theorem im₂_sub [Sub R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a - b).im₂ = a.im₂ - b.im₂ := rfl

@[simp, grind =] theorem im₃_sub [Sub R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a - b).im₃ = a.im₃ - b.im₃ := rfl

instance instSMul [SMul S R] : SMul S ℍ₃[R,c₁,c₂,c₃] where
  smul s a := ⟨s • a.re, s • a.im₁, s • a.im₂, s • a.im₃⟩

@[simp, grind =] theorem re_smul [SMul S R] (s : S) (a : ℍ₃[R,c₁,c₂,c₃]) : (s • a).re = s • a.re :=
  rfl

@[simp, grind =]
theorem im₁_smul [SMul S R] (s : S) (a : ℍ₃[R,c₁,c₂,c₃]) : (s • a).im₁ = s • a.im₁ := by rfl

@[simp, grind =]
theorem im₂_smul [SMul S R] (s : S) (a : ℍ₃[R,c₁,c₂,c₃]) : (s • a).im₂ = s • a.im₂ := by rfl

@[simp, grind =]
theorem im₃_smul [SMul S R] (s : S) (a : ℍ₃[R,c₁,c₂,c₃]) : (s • a).im₃ = s • a.im₃ := by rfl

instance instIsScalarTower [SMul S R] [SMul T R] [SMul S T] [IsScalarTower S T R] :
    IsScalarTower S T ℍ₃[R,c₁,c₂,c₃] where
  smul_assoc s t x := by ext <;> exact smul_assoc s t _

instance instSMulCommClass [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T ℍ₃[R,c₁,c₂,c₃] where
  smul_comm s t x := by ext <;> exact smul_comm s t _

instance instAddCommGroup [AddCommGroup R] : AddCommGroup ℍ₃[R,c₁,c₂,c₃] :=
  (equivProd c₁ c₂ c₃).injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [Semiring S] [AddCommGroup R] [Module S R] : Module S ℍ₃[R,c₁,c₂,c₃] :=
  (addEquivProd c₁ c₂ c₃).injective.module S (addEquivProd c₁ c₂ c₃).toAddMonoidHom fun _ _ ↦ rfl

@[simp, norm_cast]
theorem coe_add [AddZeroClass R] (x y : R) :
    ((x + y : R) : ℍ₃[R,c₁,c₂,c₃]) = (x : ℍ₃[R,c₁,c₂,c₃]) + y := by ext <;> simp

@[simp, norm_cast]
theorem coe_neg [AddGroup R] (x : R) :
    ((-x : R) : ℍ₃[R,c₁,c₂,c₃]) = -(x : ℍ₃[R,c₁,c₂,c₃]) := by ext <;> simp

@[simp, norm_cast]
theorem coe_sub [AddGroup R] (x y : R) :
    ((x - y : R) : ℍ₃[R,c₁,c₂,c₃]) = (x : ℍ₃[R,c₁,c₂,c₃]) - y := by ext <;> simp

@[simp, norm_cast]
theorem coe_smul [Zero R] [SMulZeroClass S R] (s : S) (x : R) :
    ((s • x : R) : ℍ₃[R,c₁,c₂,c₃]) = s • (x : ℍ₃[R,c₁,c₂,c₃]) := by ext <;> simp

@[simp] theorem im_add [AddZeroClass R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a + b).im = a.im + b.im := by
  ext <;> simp

@[simp] theorem im_neg [AddGroup R] (a : ℍ₃[R,c₁,c₂,c₃]) : (-a).im = -a.im := by ext <;> simp

@[simp] theorem im_sub [AddGroup R] (a b : ℍ₃[R,c₁,c₂,c₃]) : (a - b).im = a.im - b.im := by
  ext <;> simp

@[simp]
theorem im_smul [Zero R] [SMulZeroClass S R] (s : S) (a : ℍ₃[R,c₁,c₂,c₃]) :
    (s • a).im = s • a.im := by ext <;> simp

@[simp]
theorem re_add_im [AddZeroClass R] (a : ℍ₃[R,c₁,c₂,c₃]) : (a.re : ℍ₃[R,c₁,c₂,c₃]) + a.im = a := by
  ext <;> simp

@[simp, grind =]
theorem re_sum {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → ℍ₃[R,c₁,c₂,c₃]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' re fun _ _ ↦ rfl) f s

@[simp, grind =]
theorem im₁_sum {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → ℍ₃[R,c₁,c₂,c₃]) :
    (∑ i ∈ s, f i).im₁ = ∑ i ∈ s, (f i).im₁ :=
  map_sum (AddMonoidHom.mk' im₁ fun _ _ ↦ rfl) f s

@[simp, grind =]
theorem im₂_sum {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → ℍ₃[R,c₁,c₂,c₃]) :
    (∑ i ∈ s, f i).im₂ = ∑ i ∈ s, (f i).im₂ :=
  map_sum (AddMonoidHom.mk' im₂ fun _ _ ↦ rfl) f s

@[simp, grind =]
theorem im₃_sum {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → ℍ₃[R,c₁,c₂,c₃]) :
    (∑ i ∈ s, f i).im₃ = ∑ i ∈ s, (f i).im₃ :=
  map_sum (AddMonoidHom.mk' im₃ fun _ _ ↦ rfl) f s

end AddGroupAndSMul

section RingStarAlgebra

variable {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}

/-- Coordinate multiplication on `ℍ₃[R,c₁,c₂,c₃]` following Şentürk and Ünal:
`e₁^2 = -c₁c₂`, `e₂^2 = -c₁c₃`, `e₃^2 = -c₂c₃`, `e₁e₂ = c₁e₃`, `e₃e₁ = c₂e₂`, `e₂e₃ = c₃e₁`. -/
instance instMul : Mul ℍ₃[R,c₁,c₂,c₃] where
  mul a b :=
    ⟨a.re * b.re - c₁ * c₂ * a.im₁ * b.im₁ - c₁ * c₃ * a.im₂ * b.im₂ - c₂ * c₃ * a.im₃ * b.im₃,
     a.re * b.im₁ + a.im₁ * b.re + c₃ * (a.im₂ * b.im₃ - a.im₃ * b.im₂),
     a.re * b.im₂ + a.im₂ * b.re - c₂ * (a.im₁ * b.im₃ - a.im₃ * b.im₁),
     a.re * b.im₃ + a.im₃ * b.re + c₁ * (a.im₁ * b.im₂ - a.im₂ * b.im₁)⟩

@[simp, grind =]
theorem re_mul (a b : ℍ₃[R,c₁,c₂,c₃]) :
    (a * b).re =
      a.re * b.re - c₁ * c₂ * a.im₁ * b.im₁ - c₁ * c₃ * a.im₂ * b.im₂ -
        c₂ * c₃ * a.im₃ * b.im₃ := by rfl

@[simp, grind =]
theorem im₁_mul (a b : ℍ₃[R,c₁,c₂,c₃]) :
    (a * b).im₁ = a.re * b.im₁ + a.im₁ * b.re + c₃ * (a.im₂ * b.im₃ - a.im₃ * b.im₂) := by rfl

@[simp, grind =]
theorem im₂_mul (a b : ℍ₃[R,c₁,c₂,c₃]) :
    (a * b).im₂ = a.re * b.im₂ + a.im₂ * b.re - c₂ * (a.im₁ * b.im₃ - a.im₃ * b.im₁) := by rfl

@[simp, grind =]
theorem im₃_mul (a b : ℍ₃[R,c₁,c₂,c₃]) :
    (a * b).im₃ = a.re * b.im₃ + a.im₃ * b.re + c₁ * (a.im₁ * b.im₂ - a.im₂ * b.im₁) := by rfl

instance instAddCommGroupWithOne : AddCommGroupWithOne ℍ₃[R,c₁,c₂,c₃] where
  natCast n := ((n : R) : ℍ₃[R,c₁,c₂,c₃])
  natCast_zero := by simp
  natCast_succ _ := by simp
  intCast z := ((z : R) : ℍ₃[R,c₁,c₂,c₃])
  intCast_ofNat _ := congrArg coe (Int.cast_natCast _)
  intCast_negSucc n := by
    change coe _ = -coe _
    rw [Int.cast_negSucc, coe_neg]

@[simp, norm_cast, grind =] theorem re_natCast (n : ℕ) : (n : ℍ₃[R,c₁,c₂,c₃]).re = n := by rfl

@[simp, norm_cast, grind =] theorem im₁_natCast (n : ℕ) : (n : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₂_natCast (n : ℕ) : (n : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₃_natCast (n : ℕ) : (n : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[norm_cast] theorem coe_natCast (n : ℕ) : ((n : R) : ℍ₃[R,c₁,c₂,c₃]) = n := by rfl

@[simp, norm_cast, grind =] theorem re_intCast (z : ℤ) : (z : ℍ₃[R,c₁,c₂,c₃]).re = z := by rfl

@[simp, norm_cast, grind =] theorem im₁_intCast (z : ℤ) : (z : ℍ₃[R,c₁,c₂,c₃]).im₁ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₂_intCast (z : ℤ) : (z : ℍ₃[R,c₁,c₂,c₃]).im₂ = 0 := by rfl

@[simp, norm_cast, grind =] theorem im₃_intCast (z : ℤ) : (z : ℍ₃[R,c₁,c₂,c₃]).im₃ = 0 := by rfl

@[norm_cast] theorem coe_intCast (z : ℤ) : ((z : R) : ℍ₃[R,c₁,c₂,c₃]) = z := by rfl

instance instRing : Ring ℍ₃[R,c₁,c₂,c₃] where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

@[simp, norm_cast]
theorem coe_mul (x y : R) : ((x * y : R) : ℍ₃[R,c₁,c₂,c₃]) = (x : ℍ₃[R,c₁,c₂,c₃]) * y := by
  ext <;> simp

instance instAlgebra : Algebra R ℍ₃[R,c₁,c₂,c₃] where
  algebraMap :=
    { toFun := coe
      map_one' := by rfl
      map_mul' := coe_mul
      map_zero' := by rfl
      map_add' := coe_add }
  commutes' r q := by
    change coe r * q = q * coe r
    ext <;> simp [coe_def, mul_comm]
  smul_def' r q := by
    change r • q = coe r * q
    ext <;> simp [coe_def]

@[simp, grind =]
theorem algebraMap_eq (r : R) : algebraMap R ℍ₃[R,c₁,c₂,c₃] r = (r : ℍ₃[R,c₁,c₂,c₃]) := by rfl

theorem coe_algebraMap : ⇑(algebraMap R ℍ₃[R,c₁,c₂,c₃]) = coe := by rfl

theorem algebraMap_injective : Function.Injective (algebraMap R ℍ₃[R,c₁,c₂,c₃]) := coe_injective

@[simp, norm_cast]
theorem coe_pow (x : R) (n : ℕ) :
    ((x ^ n : R) : ℍ₃[R,c₁,c₂,c₃]) = (x : ℍ₃[R,c₁,c₂,c₃]) ^ n :=
  (algebraMap R ℍ₃[R,c₁,c₂,c₃]).map_pow x n

theorem coe_commutes (r : R) (q : ℍ₃[R,c₁,c₂,c₃]) : (r : ℍ₃[R,c₁,c₂,c₃]) * q = q * r :=
  Algebra.commutes r q

theorem coe_mul_eq_smul (r : R) (q : ℍ₃[R,c₁,c₂,c₃]) : (r : ℍ₃[R,c₁,c₂,c₃]) * q = r • q :=
  (Algebra.smul_def r q).symm

theorem mul_coe_eq_smul (r : R) (q : ℍ₃[R,c₁,c₂,c₃]) : q * (r : ℍ₃[R,c₁,c₂,c₃]) = r • q := by
  rw [← coe_commutes, coe_mul_eq_smul]

theorem smul_coe (r s : R) : r • (s : ℍ₃[R,c₁,c₂,c₃]) = ↑(r * s) := by
  rw [← coe_smul, smul_eq_mul]

/-- Quaternion conjugation `star q = ⟨q.re, -q.im₁, -q.im₂, -q.im₃⟩` on `ℍ₃[R,c₁,c₂,c₃]`. -/
instance instStar : Star ℍ₃[R,c₁,c₂,c₃] where
  star q := ⟨q.re, -q.im₁, -q.im₂, -q.im₃⟩

theorem star_def (q : ℍ₃[R,c₁,c₂,c₃]) : star q = ⟨q.re, -q.im₁, -q.im₂, -q.im₃⟩ := by rfl

@[simp, grind =] theorem re_star (q : ℍ₃[R,c₁,c₂,c₃]) : (star q).re = q.re := by rfl

@[simp, grind =] theorem im₁_star (q : ℍ₃[R,c₁,c₂,c₃]) : (star q).im₁ = -q.im₁ := by rfl

@[simp, grind =] theorem im₂_star (q : ℍ₃[R,c₁,c₂,c₃]) : (star q).im₂ = -q.im₂ := by rfl

@[simp, grind =] theorem im₃_star (q : ℍ₃[R,c₁,c₂,c₃]) : (star q).im₃ = -q.im₃ := by rfl

instance instStarRing : StarRing ℍ₃[R,c₁,c₂,c₃] where
  star_involutive q := by ext <;> simp
  star_mul a b := by ext <;> simp <;> ring
  star_add a b := by ext <;> simp [add_comm]

@[simp, norm_cast] theorem star_coe (r : R) : star (r : ℍ₃[R,c₁,c₂,c₃]) = r := by ext <;> simp

@[simp]
theorem star_smul (r : R) (q : ℍ₃[R,c₁,c₂,c₃]) : star (r • q) = r • star q := by ext <;> simp

@[simp] theorem star_e₁ : star (e₁ : ℍ₃[R,c₁,c₂,c₃]) = -e₁ := by ext <;> simp

@[simp] theorem star_e₂ : star (e₂ : ℍ₃[R,c₁,c₂,c₃]) = -e₂ := by ext <;> simp

@[simp] theorem star_e₃ : star (e₃ : ℍ₃[R,c₁,c₂,c₃]) = -e₃ := by ext <;> simp

@[simp] theorem star_im (q : ℍ₃[R,c₁,c₂,c₃]) : star q.im = -q.im := by ext <;> simp

/-- Unique expansion of any `q : ℍ₃[R,c₁,c₂,c₃]` along `1, e₁, e₂, e₃`. -/
theorem eq_coe_add_smul (q : ℍ₃[R,c₁,c₂,c₃]) :
    q = (q.re : ℍ₃[R,c₁,c₂,c₃]) + q.im₁ • e₁ + q.im₂ • e₂ + q.im₃ • e₃ := by ext <;> simp

/-- Coordinate constructor expressed in the basis `1, e₁, e₂, e₃`. -/
theorem mk_eq_coe_add_smul (q₀ q₁ q₂ q₃ : R) :
    (⟨q₀, q₁, q₂, q₃⟩ : ℍ₃[R,c₁,c₂,c₃]) =
      (q₀ : ℍ₃[R,c₁,c₂,c₃]) + q₁ • e₁ + q₂ • e₂ + q₃ • e₃ :=
  eq_coe_add_smul ⟨q₀, q₁, q₂, q₃⟩

/-! ### Basis multiplication table -/

@[simp, grind =]
theorem e₁_mul_e₁ : (e₁ : ℍ₃[R,c₁,c₂,c₃]) * e₁ = ((-(c₁ * c₂) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp

@[simp, grind =]
theorem e₂_mul_e₂ : (e₂ : ℍ₃[R,c₁,c₂,c₃]) * e₂ = ((-(c₁ * c₃) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp

@[simp, grind =]
theorem e₃_mul_e₃ : (e₃ : ℍ₃[R,c₁,c₂,c₃]) * e₃ = ((-(c₂ * c₃) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp

theorem e₁_sq : (e₁ : ℍ₃[R,c₁,c₂,c₃]) ^ 2 = ((-(c₁ * c₂) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  rw [sq, e₁_mul_e₁]

theorem e₂_sq : (e₂ : ℍ₃[R,c₁,c₂,c₃]) ^ 2 = ((-(c₁ * c₃) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  rw [sq, e₂_mul_e₂]

theorem e₃_sq : (e₃ : ℍ₃[R,c₁,c₂,c₃]) ^ 2 = ((-(c₂ * c₃) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  rw [sq, e₃_mul_e₃]

@[simp, grind =] theorem e₁_mul_e₂ : (e₁ : ℍ₃[R,c₁,c₂,c₃]) * e₂ = c₁ • e₃ := by ext <;> simp

@[simp, grind =] theorem e₂_mul_e₁ : (e₂ : ℍ₃[R,c₁,c₂,c₃]) * e₁ = -(c₁ • e₃) := by ext <;> simp

@[simp, grind =] theorem e₁_mul_e₃ : (e₁ : ℍ₃[R,c₁,c₂,c₃]) * e₃ = -(c₂ • e₂) := by ext <;> simp

@[simp, grind =] theorem e₃_mul_e₁ : (e₃ : ℍ₃[R,c₁,c₂,c₃]) * e₁ = c₂ • e₂ := by ext <;> simp

@[simp, grind =] theorem e₂_mul_e₃ : (e₂ : ℍ₃[R,c₁,c₂,c₃]) * e₃ = c₃ • e₁ := by ext <;> simp

@[simp, grind =] theorem e₃_mul_e₂ : (e₃ : ℍ₃[R,c₁,c₂,c₃]) * e₂ = -(c₃ • e₁) := by ext <;> simp

/-- Triple product identity `e₁ * e₂ * e₃ = -(c₁ * c₂ * c₃)` in `ℍ₃[R,c₁,c₂,c₃]`. -/
theorem e₁_mul_e₂_mul_e₃ :
    (e₁ : ℍ₃[R,c₁,c₂,c₃]) * e₂ * e₃ = ((-(c₁ * c₂ * c₃) : R) : ℍ₃[R,c₁,c₂,c₃]) := by
  rw [e₁_mul_e₂, Algebra.smul_mul_assoc, e₃_mul_e₃, smul_coe]; congr 1; ring

/-! ### Linear equivalence and rank-`4` free module basis -/

section ModuleBasis

variable (c₁ c₂ c₃)

/-- `R`-linear coordinate equivalence `ℍ₃[R,c₁,c₂,c₃] ≃ₗ[R] (Fin 4 → R)`. -/
def linearEquivTuple : ℍ₃[R,c₁,c₂,c₃] ≃ₗ[R] (Fin 4 → R) where
  __ := addEquivTuple c₁ c₂ c₃
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp]
theorem coe_linearEquivTuple : ⇑(linearEquivTuple (R := R) c₁ c₂ c₃) = equivTuple c₁ c₂ c₃ := by rfl

@[simp]
theorem coe_linearEquivTuple_symm :
    ⇑(linearEquivTuple (R := R) c₁ c₂ c₃).symm = (equivTuple c₁ c₂ c₃).symm := by rfl

/-- Standard ordered `R`-basis `![1, e₁, e₂, e₃]` of `ℍ₃[R,c₁,c₂,c₃]`. -/
noncomputable def basisOneE : Module.Basis (Fin 4) R ℍ₃[R,c₁,c₂,c₃] :=
  .ofEquivFun (linearEquivTuple c₁ c₂ c₃)

@[simp]
theorem coe_basisOneE_repr (q : ℍ₃[R,c₁,c₂,c₃]) :
    (basisOneE c₁ c₂ c₃).repr q = ![q.re, q.im₁, q.im₂, q.im₃] := by rfl

@[simp]
theorem coe_basisOneE : ⇑(basisOneE (R := R) c₁ c₂ c₃) = ![1, e₁, e₂, e₃] := by
  rw [basisOneE, Module.Basis.coe_ofEquivFun]
  funext i
  fin_cases i <;> ext <;> simp

instance instModuleFinite : Module.Finite R ℍ₃[R,c₁,c₂,c₃] := .of_basis (basisOneE c₁ c₂ c₃)

instance instModuleFree : Module.Free R ℍ₃[R,c₁,c₂,c₃] := .of_basis (basisOneE c₁ c₂ c₃)

theorem rank_eq_four [StrongRankCondition R] : Module.rank R ℍ₃[R,c₁,c₂,c₃] = 4 := by
  rw [rank_eq_card_basis (basisOneE c₁ c₂ c₃), Fintype.card_fin]; simp

theorem finrank_eq_four [StrongRankCondition R] : Module.finrank R ℍ₃[R,c₁,c₂,c₃] = 4 := by
  rw [Module.finrank, rank_eq_four, Cardinal.toNat_ofNat]

end ModuleBasis

end RingStarAlgebra

/-! ### 2. Reduced trace, norm quadratic form, Cayley–Hamilton identity, and units -/

section TraceAndNorm

variable {R : Type*} [CommRing R]

section Bundled

variable (c₁ c₂ c₃ : R)

/-- Bundled `R`-linear reduced trace `ℍ₃[R,c₁,c₂,c₃] →ₗ[R] R` sending `q` to `2 * q.re`. -/
def reducedTrace : ℍ₃[R,c₁,c₂,c₃] →ₗ[R] R where
  toFun q := 2 * q.re
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp; ring

@[simp, grind =]
theorem reducedTrace_apply (q : ℍ₃[R,c₁,c₂,c₃]) : reducedTrace c₁ c₂ c₃ q = 2 * q.re := by rfl

/-- Diagonal reduced norm quadratic form
`q ↦ q.re ^ 2 + c₁ * c₂ * q.im₁ ^ 2 + c₁ * c₃ * q.im₂ ^ 2 + c₂ * c₃ * q.im₃ ^ 2`
on `ℍ₃[R,c₁,c₂,c₃]`. -/
def normForm : QuadraticMap R ℍ₃[R,c₁,c₂,c₃] R :=
  QuadraticMap.ofPolar
    (fun q ↦ q.re ^ 2 + c₁ * c₂ * q.im₁ ^ 2 + c₁ * c₃ * q.im₂ ^ 2 + c₂ * c₃ * q.im₃ ^ 2)
    (fun _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp [QuadraticMap.polar]; ring)
    (fun _ _ _ ↦ by simp [QuadraticMap.polar]; ring)

@[simp, grind =]
theorem normForm_apply (q : ℍ₃[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ q =
      q.re ^ 2 + c₁ * c₂ * q.im₁ ^ 2 + c₁ * c₃ * q.im₂ ^ 2 + c₂ * c₃ * q.im₃ ^ 2 := by rfl

/-- Polar bilinear form associated to `ThreeParamQuaternion.normForm`. -/
theorem polar_normForm (p q : ℍ₃[R,c₁,c₂,c₃]) :
    QuadraticMap.polar (normForm c₁ c₂ c₃) p q =
      2 * (p.re * q.re + c₁ * c₂ * p.im₁ * q.im₁ + c₁ * c₃ * p.im₂ * q.im₂ +
        c₂ * c₃ * p.im₃ * q.im₃) := by
  simp [QuadraticMap.polar]; ring

end Bundled

section Identities

variable {c₁ c₂ c₃ : R}

theorem self_add_star (q : ℍ₃[R,c₁,c₂,c₃]) :
    q + star q = (reducedTrace c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp [two_mul]

theorem star_add_self (q : ℍ₃[R,c₁,c₂,c₃]) :
    star q + q = (reducedTrace c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) := by
  rw [add_comm, self_add_star]

theorem star_eq_reducedTrace_sub (q : ℍ₃[R,c₁,c₂,c₃]) :
    star q = (reducedTrace c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) - q :=
  eq_sub_iff_add_eq.mpr (star_add_self q)

theorem reducedTrace_star (q : ℍ₃[R,c₁,c₂,c₃]) :
    reducedTrace c₁ c₂ c₃ (star q) = reducedTrace c₁ c₂ c₃ q := by rfl

theorem reducedTrace_coe (r : R) :
    reducedTrace c₁ c₂ c₃ (r : ℍ₃[R,c₁,c₂,c₃]) = 2 * r := by rfl

/-- Evaluation of `reducedTrace` at `1 : ℍ₃[R,c₁,c₂,c₃]`. -/
theorem reducedTrace_one : reducedTrace c₁ c₂ c₃ (1 : ℍ₃[R,c₁,c₂,c₃]) = 2 := by simp

theorem reducedTrace_mul_comm (p q : ℍ₃[R,c₁,c₂,c₃]) :
    reducedTrace c₁ c₂ c₃ (p * q) = reducedTrace c₁ c₂ c₃ (q * p) := by simp; ring

/-- Right conjugate norm identity `q * star q = ↑(normForm q)`. -/
@[simp, grind =]
theorem mul_star_self (q : ℍ₃[R,c₁,c₂,c₃]) :
    q * star q = (normForm c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp only [re_mul, im₁_mul, im₂_mul, im₃_mul, re_star, im₁_star, im₂_star, im₃_star,
    re_coe, im₁_coe, im₂_coe, im₃_coe, normForm_apply] <;> ring

/-- Left conjugate norm identity `star q * q = ↑(normForm q)`. -/
@[simp, grind =]
theorem star_mul_self (q : ℍ₃[R,c₁,c₂,c₃]) :
    star q * q = (normForm c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) := by
  ext <;> simp only [re_mul, im₁_mul, im₂_mul, im₃_mul, re_star, im₁_star, im₂_star, im₃_star,
    re_coe, im₁_coe, im₂_coe, im₃_coe, normForm_apply] <;> ring

/-- Conjugation preserves `ThreeParamQuaternion.normForm`. -/
theorem normForm_star (q : ℍ₃[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (star q) = normForm c₁ c₂ c₃ q := by simp

/-- Evaluation of `normForm` on a central scalar `(r : ℍ₃[R,c₁,c₂,c₃])`. -/
theorem normForm_coe (r : R) : normForm c₁ c₂ c₃ (r : ℍ₃[R,c₁,c₂,c₃]) = r ^ 2 := by simp

/-- Evaluation of `normForm` at `1`. -/
theorem normForm_one : normForm c₁ c₂ c₃ (1 : ℍ₃[R,c₁,c₂,c₃]) = 1 := by simp

/-- Evaluation of `normForm` at `e₁`. -/
theorem normForm_e₁ : normForm c₁ c₂ c₃ (e₁ : ℍ₃[R,c₁,c₂,c₃]) = c₁ * c₂ := by simp

/-- Evaluation of `normForm` at `e₂`. -/
theorem normForm_e₂ : normForm c₁ c₂ c₃ (e₂ : ℍ₃[R,c₁,c₂,c₃]) = c₁ * c₃ := by simp

/-- Evaluation of `normForm` at `e₃`. -/
theorem normForm_e₃ : normForm c₁ c₂ c₃ (e₃ : ℍ₃[R,c₁,c₂,c₃]) = c₂ * c₃ := by simp

/-- Multiplicativity of `ThreeParamQuaternion.normForm` across products. -/
@[grind =]
theorem normForm_mul (p q : ℍ₃[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (p * q) = normForm c₁ c₂ c₃ p * normForm c₁ c₂ c₃ q := by
  apply coe_injective (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
  rw [← mul_star_self, star_mul, ← mul_assoc, mul_assoc p q (star q), mul_star_self,
    mul_coe_eq_smul, Algebra.smul_mul_assoc, mul_star_self, smul_coe, mul_comm]

/-- `ThreeParamQuaternion.normForm` bundled as a monoid-with-zero homomorphism
`ℍ₃[R,c₁,c₂,c₃] →*₀ R`. -/
def normFormMonoidHom (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] →*₀ R where
  toFun := normForm c₁ c₂ c₃
  map_zero' := by simp
  map_one' := by simp
  map_mul' := normForm_mul

@[simp]
theorem normFormMonoidHom_apply (c₁ c₂ c₃ : R) (q : ℍ₃[R,c₁,c₂,c₃]) :
    normFormMonoidHom c₁ c₂ c₃ q = normForm c₁ c₂ c₃ q := by rfl

/-- Characteristic-free quadratic Cayley–Hamilton identity
`q ^ 2 - reducedTrace q • q + ↑(normForm q) = 0` in `ℍ₃[R,c₁,c₂,c₃]`. -/
theorem sq_sub_reducedTrace_smul_add_normForm (q : ℍ₃[R,c₁,c₂,c₃]) :
    q ^ 2 - reducedTrace c₁ c₂ c₃ q • q + (normForm c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) = 0 := by
  rw [← mul_star_self, star_eq_reducedTrace_sub, mul_sub, mul_coe_eq_smul, sq]; abel

/-- Every pure element (`q.re = 0`) satisfies `q ^ 2 = -↑(normForm q)`. -/
theorem sq_of_re_eq_zero {q : ℍ₃[R,c₁,c₂,c₃]} (hq : q.re = 0) :
    q ^ 2 = -(normForm c₁ c₂ c₃ q : ℍ₃[R,c₁,c₂,c₃]) := by
  have h := sq_sub_reducedTrace_smul_add_normForm q
  simp only [reducedTrace_apply, hq, mul_zero, zero_smul, sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Explicit unit constructed from `q` when `normForm c₁ c₂ c₃ q = u` for `u : Rˣ`. -/
def unitOfNormUnit (q : ℍ₃[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ q = u) :
    (ℍ₃[R,c₁,c₂,c₃])ˣ where
  val := q
  inv := (↑u⁻¹ : R) • star q
  val_inv := by rw [Algebra.mul_smul_comm, mul_star_self, hu, smul_coe, Units.inv_mul, coe_one]
  inv_val := by rw [Algebra.smul_mul_assoc, star_mul_self, hu, smul_coe, Units.inv_mul, coe_one]

@[simp]
theorem val_unitOfNormUnit (q : ℍ₃[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ q = u) :
    (unitOfNormUnit q u hu : ℍ₃[R,c₁,c₂,c₃]) = q := by rfl

@[simp]
theorem val_inv_unitOfNormUnit (q : ℍ₃[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ q = u) :
    (↑(unitOfNormUnit q u hu)⁻¹ : ℍ₃[R,c₁,c₂,c₃]) = (↑u⁻¹ : R) • star q := by rfl

/-- Invertibility criterion: `q : ℍ₃[R,c₁,c₂,c₃]` is a unit iff `normForm c₁ c₂ c₃ q` is a unit
in `R`. -/
theorem isUnit_iff_isUnit_normForm (q : ℍ₃[R,c₁,c₂,c₃]) :
    IsUnit q ↔ IsUnit (normForm c₁ c₂ c₃ q) :=
  ⟨fun hq ↦ hq.map (normFormMonoidHom c₁ c₂ c₃), fun ⟨u, hu⟩ ↦ ⟨unitOfNormUnit q u hu.symm, rfl⟩⟩

end Identities

end TraceAndNorm

/-! ### 3. Universal ternary even Clifford algebra isomorphism -/

section EvenClifford

variable {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)

/-- Diagonal ternary quadratic form `Q(x₀, x₁, x₂) = -c₃ x₀² - c₂ x₁² - c₁ x₂²` on `Fin 3 → R`
whose even Clifford algebra is canonically isomorphic to `ℍ₃[R,c₁,c₂,c₃]`. -/
def ternaryQuadForm : QuadraticForm R (Fin 3 → R) :=
  QuadraticMap.weightedSumSquares R ![-c₃, -c₂, -c₁]

@[simp]
theorem ternaryQuadForm_apply (x : Fin 3 → R) :
    ternaryQuadForm c₁ c₂ c₃ x =
      -(c₃ * (x 0 * x 0)) - c₂ * (x 1 * x 1) - c₁ * (x 2 * x 2) := by
  simp [ternaryQuadForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]; ring

/-- Canonical `EvenHom` from `ternaryQuadForm c₁ c₂ c₃` into `ℍ₃[R,c₁,c₂,c₃]` sending `(x, y)` to
`⟨-c₃ x₀ y₀ - c₂ x₁ y₁ - c₁ x₂ y₂, x₁ y₂ - x₂ y₁, x₂ y₀ - x₀ y₂, x₀ y₁ - x₁ y₀⟩`. -/
def evenCliffordBilin :
    CliffordAlgebra.EvenHom (ternaryQuadForm c₁ c₂ c₃) ℍ₃[R,c₁,c₂,c₃] where
  bilin :=
    LinearMap.mk₂ R
      (fun x y ↦
        ⟨-c₃ * x 0 * y 0 - c₂ * x 1 * y 1 - c₁ * x 2 * y 2,
         x 1 * y 2 - x 2 * y 1,
         x 2 * y 0 - x 0 * y 2,
         x 0 * y 1 - x 1 * y 0⟩)
      (fun _ _ _ ↦ by ext <;> simp <;> ring)
      (fun _ _ _ ↦ by ext <;> simp <;> ring)
      (fun _ _ _ ↦ by ext <;> simp <;> ring)
      (fun _ _ _ ↦ by ext <;> simp <;> ring)
  contract _ := by ext <;> simp [LinearMap.mk₂_apply] <;> ring
  contract_mid _ _ _ := by ext <;> simp [LinearMap.mk₂_apply] <;> ring

@[simp]
theorem evenCliffordBilin_apply (x y : Fin 3 → R) :
    (evenCliffordBilin c₁ c₂ c₃).bilin x y =
      ⟨-c₃ * x 0 * y 0 - c₂ * x 1 * y 1 - c₁ * x 2 * y 2,
       x 1 * y 2 - x 2 * y 1,
       x 2 * y 0 - x 0 * y 2,
       x 0 * y 1 - x 1 * y 0⟩ := by rfl

/-- Canonical `R`-algebra morphism `CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃) →ₐ[R]
ℍ₃[R,c₁,c₂,c₃]` obtained via `CliffordAlgebra.even.lift`. -/
def fromEvenClifford :
    CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃) →ₐ[R] ℍ₃[R,c₁,c₂,c₃] :=
  CliffordAlgebra.even.lift (ternaryQuadForm c₁ c₂ c₃) (evenCliffordBilin c₁ c₂ c₃)

@[simp]
theorem fromEvenClifford_ι (x y : Fin 3 → R) :
    fromEvenClifford c₁ c₂ c₃ ((CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin x y) =
      ⟨-c₃ * x 0 * y 0 - c₂ * x 1 * y 1 - c₁ * x 2 * y 2,
       x 1 * y 2 - x 2 * y 1,
       x 2 * y 0 - x 0 * y 2,
       x 0 * y 1 - x 1 * y 0⟩ :=
  CliffordAlgebra.even.lift_ι _ _ x y

private lemma ternaryQuadForm_isOrtho {a b : Fin 3} (hab : a ≠ b) :
    (ternaryQuadForm c₁ c₂ c₃).IsOrtho (Pi.single a (1 : R)) (Pi.single b (1 : R)) := by
  rw [QuadraticMap.isOrtho_def]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> ring

private lemma evenBilin_swap {a b : Fin 3} (hab : a ≠ b) :
    (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1) =
      -(CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
        (Pi.single b 1) (Pi.single a 1) :=
  Subtype.ext <| CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (ternaryQuadForm_isOrtho c₁ c₂ c₃ hab)

private lemma evenBilin_sq {a b : Fin 3} (hab : a ≠ b) :
    (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1) *
        (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1) =
      algebraMap R _
        (-(ternaryQuadForm c₁ c₂ c₃ (Pi.single a 1) *
          ternaryQuadForm c₁ c₂ c₃ (Pi.single b 1))) := by
  calc (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1) *
          (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1)
      = (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single b 1) *
          (-(CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
            (Pi.single b 1) (Pi.single a 1)) := by
        conv_lhs => rhs; rw [evenBilin_swap c₁ c₂ c₃ hab]
    _ = -(ternaryQuadForm c₁ c₂ c₃ (Pi.single b 1) •
          (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
            (Pi.single a 1) (Pi.single a 1)) := by
        rw [mul_neg, (CliffordAlgebra.even.ι _).contract_mid]
    _ = algebraMap R _
          (-(ternaryQuadForm c₁ c₂ c₃ (Pi.single a 1) *
            ternaryQuadForm c₁ c₂ c₃ (Pi.single b 1))) := by
        rw [(CliffordAlgebra.even.ι _).contract, Algebra.smul_def, ← map_mul, ← map_neg]
        congr 1; ring

private lemma evenBilin_mul_anticomm {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) :
    (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single b 1) (Pi.single a 1) *
        (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single c 1) (Pi.single b 1) =
      ternaryQuadForm c₁ c₂ c₃ (Pi.single b 1) •
        (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin (Pi.single a 1) (Pi.single c 1) :=
  by
  rw [evenBilin_swap c₁ c₂ c₃ hab.symm, evenBilin_swap c₁ c₂ c₃ hbc.symm, neg_mul_neg,
    (CliffordAlgebra.even.ι _).contract_mid]

/-- Canonical `R`-algebra morphism `ℍ₃[R,c₁,c₂,c₃] →ₐ[R]
CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃)` sending `1, e₁, e₂, e₃` to
`1, ι(v₁)ι(v₂), ι(v₂)ι(v₀), ι(v₀)ι(v₁)`. -/
def toEvenClifford :
    ℍ₃[R,c₁,c₂,c₃] →ₐ[R] CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃) where
  toFun q :=
    algebraMap R _ q.re +
      q.im₁ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
        (Pi.single 1 1) (Pi.single 2 1) +
      q.im₂ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
        (Pi.single 2 1) (Pi.single 0 1) +
      q.im₃ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
        (Pi.single 0 1) (Pi.single 1 1)
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by simp only [re_add, im₁_add, im₂_add, im₃_add, map_add, add_smul]; abel
  commutes' r := by simp
  map_mul' p q := by
    let B := (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
    have hq0 : ternaryQuadForm c₁ c₂ c₃ (Pi.single 0 1) = -c₃ := by simp
    have hq1 : ternaryQuadForm c₁ c₂ c₃ (Pi.single 1 1) = -c₂ := by simp
    have hq2 : ternaryQuadForm c₁ c₂ c₃ (Pi.single 2 1) = -c₁ := by simp
    have h11 : B (Pi.single 1 1) (Pi.single 2 1) * B (Pi.single 1 1) (Pi.single 2 1) =
        algebraMap R _ (-(c₁ * c₂)) := by
      rw [evenBilin_sq c₁ c₂ c₃ (by decide), hq1, hq2]; congr 1; ring
    have h22 : B (Pi.single 2 1) (Pi.single 0 1) * B (Pi.single 2 1) (Pi.single 0 1) =
        algebraMap R _ (-(c₁ * c₃)) := by
      rw [evenBilin_sq c₁ c₂ c₃ (by decide), hq2, hq0]; congr 1; ring
    have h33 : B (Pi.single 0 1) (Pi.single 1 1) * B (Pi.single 0 1) (Pi.single 1 1) =
        algebraMap R _ (-(c₂ * c₃)) := by
      rw [evenBilin_sq c₁ c₂ c₃ (by decide), hq0, hq1]; congr 1; ring
    have h12 : B (Pi.single 1 1) (Pi.single 2 1) * B (Pi.single 2 1) (Pi.single 0 1) =
        c₁ • B (Pi.single 0 1) (Pi.single 1 1) := by
      rw [(CliffordAlgebra.even.ι _).contract_mid, hq2, evenBilin_swap c₁ c₂ c₃ (by decide),
        smul_neg, neg_smul, neg_neg]
    have h21 : B (Pi.single 2 1) (Pi.single 0 1) * B (Pi.single 1 1) (Pi.single 2 1) =
        -(c₁ • B (Pi.single 0 1) (Pi.single 1 1)) := by
      rw [evenBilin_mul_anticomm c₁ c₂ c₃ (by decide) (by decide), hq2, neg_smul]
    have h31 : B (Pi.single 0 1) (Pi.single 1 1) * B (Pi.single 1 1) (Pi.single 2 1) =
        c₂ • B (Pi.single 2 1) (Pi.single 0 1) := by
      rw [(CliffordAlgebra.even.ι _).contract_mid, hq1, evenBilin_swap c₁ c₂ c₃ (by decide),
        smul_neg, neg_smul, neg_neg]
    have h13 : B (Pi.single 1 1) (Pi.single 2 1) * B (Pi.single 0 1) (Pi.single 1 1) =
        -(c₂ • B (Pi.single 2 1) (Pi.single 0 1)) := by
      rw [evenBilin_mul_anticomm c₁ c₂ c₃ (by decide) (by decide), hq1, neg_smul]
    have h23 : B (Pi.single 2 1) (Pi.single 0 1) * B (Pi.single 0 1) (Pi.single 1 1) =
        c₃ • B (Pi.single 1 1) (Pi.single 2 1) := by
      rw [(CliffordAlgebra.even.ι _).contract_mid, hq0, evenBilin_swap c₁ c₂ c₃ (by decide),
        smul_neg, neg_smul, neg_neg]
    have h32 : B (Pi.single 0 1) (Pi.single 1 1) * B (Pi.single 2 1) (Pi.single 0 1) =
        -(c₃ • B (Pi.single 1 1) (Pi.single 2 1)) := by
      rw [evenBilin_mul_anticomm c₁ c₂ c₃ (by decide) (by decide), hq0, neg_smul]
    change algebraMap R _ (p * q).re + (p * q).im₁ • B (Pi.single 1 1) (Pi.single 2 1) +
        (p * q).im₂ • B (Pi.single 2 1) (Pi.single 0 1) +
        (p * q).im₃ • B (Pi.single 0 1) (Pi.single 1 1) =
      (algebraMap R _ p.re + p.im₁ • B (Pi.single 1 1) (Pi.single 2 1) +
        p.im₂ • B (Pi.single 2 1) (Pi.single 0 1) + p.im₃ • B (Pi.single 0 1) (Pi.single 1 1)) *
      (algebraMap R _ q.re + q.im₁ • B (Pi.single 1 1) (Pi.single 2 1) +
        q.im₂ • B (Pi.single 2 1) (Pi.single 0 1) + q.im₃ • B (Pi.single 0 1) (Pi.single 1 1))
    simp only [re_mul, im₁_mul, im₂_mul, im₃_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      h11, h22, h33, h12, h21, h31, h13, h23, h32, Algebra.algebraMap_eq_smul_one, one_mul,
      mul_one, smul_neg, ← smul_assoc, smul_eq_mul, map_sub, map_neg]
    module

theorem toEvenClifford_apply (q : ℍ₃[R,c₁,c₂,c₃]) :
    toEvenClifford c₁ c₂ c₃ q =
      algebraMap R _ q.re +
        q.im₁ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
          (Pi.single 1 1) (Pi.single 2 1) +
        q.im₂ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
          (Pi.single 2 1) (Pi.single 0 1) +
        q.im₃ • (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
          (Pi.single 0 1) (Pi.single 1 1) := by rfl

theorem fromEvenClifford_comp_toEvenClifford :
    (fromEvenClifford c₁ c₂ c₃).comp (toEvenClifford c₁ c₂ c₃) = AlgHom.id R _ := by
  ext q : 1
  simp only [AlgHom.comp_apply, AlgHom.id_apply, toEvenClifford_apply, map_add, map_smul,
    AlgHom.commutes, fromEvenClifford_ι, algebraMap_eq]
  ext <;> simp

private lemma fin_three_eq_sum_single (x : Fin 3 → R) :
    x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

theorem toEvenClifford_comp_fromEvenClifford :
    (toEvenClifford c₁ c₂ c₃).comp (fromEvenClifford c₁ c₂ c₃) = AlgHom.id R _ := by
  apply CliffordAlgebra.even.algHom_ext
  rw [CliffordAlgebra.EvenHom.ext_iff]
  apply LinearMap.ext₂
  intro x y
  change toEvenClifford c₁ c₂ c₃
      (fromEvenClifford c₁ c₂ c₃
        ((CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin x y)) =
    (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin x y
  rw [fromEvenClifford_ι, toEvenClifford_apply]
  have hx := fin_three_eq_sum_single x
  have hy := fin_three_eq_sum_single y
  conv_rhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have h00 : (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
      (Pi.single 0 1) (Pi.single 0 1) = algebraMap R _ (-c₃) := by
    rw [(CliffordAlgebra.even.ι _).contract]; congr 1; simp
  have h11 : (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
      (Pi.single 1 1) (Pi.single 1 1) = algebraMap R _ (-c₂) := by
    rw [(CliffordAlgebra.even.ι _).contract]; congr 1; simp
  have h22 : (CliffordAlgebra.even.ι (ternaryQuadForm c₁ c₂ c₃)).bilin
      (Pi.single 2 1) (Pi.single 2 1) = algebraMap R _ (-c₁) := by
    rw [(CliffordAlgebra.even.ι _).contract]; congr 1; simp
  rw [h00, h11, h22, evenBilin_swap c₁ c₂ c₃ (by decide : (1 : Fin 3) ≠ 0),
    evenBilin_swap c₁ c₂ c₃ (by decide : (0 : Fin 3) ≠ 2),
    evenBilin_swap c₁ c₂ c₃ (by decide : (2 : Fin 3) ≠ 1)]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_neg, ← smul_assoc, smul_eq_mul]
  module

/-- Universal `R`-algebra isomorphism `ℍ₃[R,c₁,c₂,c₃] ≃ₐ[R]
CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃)`, valid over every commutative ring `R` and for
arbitrary parameters `c₁, c₂, c₃ : R` with zero unit or characteristic hypotheses. -/
def evenCliffordEquiv :
    ℍ₃[R,c₁,c₂,c₃] ≃ₐ[R] CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃) :=
  AlgEquiv.ofAlgHom (toEvenClifford c₁ c₂ c₃) (fromEvenClifford c₁ c₂ c₃)
    (toEvenClifford_comp_fromEvenClifford c₁ c₂ c₃)
    (fromEvenClifford_comp_toEvenClifford c₁ c₂ c₃)

@[simp]
theorem evenCliffordEquiv_apply (q : ℍ₃[R,c₁,c₂,c₃]) :
    evenCliffordEquiv c₁ c₂ c₃ q = toEvenClifford c₁ c₂ c₃ q := by rfl

@[simp]
theorem evenCliffordEquiv_symm_apply
    (x : CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃)) :
    (evenCliffordEquiv c₁ c₂ c₃).symm x = fromEvenClifford c₁ c₂ c₃ x := by rfl

/-- `evenCliffordEquiv` intertwines quaternion conjugation `star` on `ℍ₃[R,c₁,c₂,c₃]` with
`CliffordAlgebra.reverseEven` on `CliffordAlgebra.even (ternaryQuadForm c₁ c₂ c₃)`. -/
theorem evenCliffordEquiv_star (q : ℍ₃[R,c₁,c₂,c₃]) :
    CliffordAlgebra.reverseEven (ternaryQuadForm c₁ c₂ c₃) (evenCliffordEquiv c₁ c₂ c₃ q) =
      evenCliffordEquiv c₁ c₂ c₃ (star q) := by
  simp only [evenCliffordEquiv_apply, toEvenClifford_apply, re_star, im₁_star, im₂_star, im₃_star,
    map_add, map_smul, CliffordAlgebra.reverseEven_algebraMap,
    CliffordAlgebra.reverseEven_even_ι_bilin_of_isOrtho
      (ternaryQuadForm_isOrtho c₁ c₂ c₃ (by decide : (1 : Fin 3) ≠ 2)),
    CliffordAlgebra.reverseEven_even_ι_bilin_of_isOrtho
      (ternaryQuadForm_isOrtho c₁ c₂ c₃ (by decide : (2 : Fin 3) ≠ 0)),
    CliffordAlgebra.reverseEven_even_ι_bilin_of_isOrtho
      (ternaryQuadForm_isOrtho c₁ c₂ c₃ (by decide : (0 : Fin 3) ≠ 1)),
    smul_neg, neg_smul]

end EvenClifford

/-! ### 4. Specializations to classical, Hamilton, split, and semi-quaternion algebras -/

section Specializations

variable {R : Type*} [CommRing R]

/-- Coordinate identity isomorphism `ℍ₃[R,1,c₂,c₃] ≃ₐ[R] QuaternionAlgebra R (-c₂) 0 (-c₃)`
for arbitrary `c₂, c₃ : R`. -/
def toQuaternionAlgebraEquiv (c₂ c₃ : R) :
    ℍ₃[R,1,c₂,c₃] ≃ₐ[R] QuaternionAlgebra R (-c₂) 0 (-c₃) where
  toFun q := ⟨q.re, q.im₁, q.im₂, q.im₃⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem toQuaternionAlgebraEquiv_apply (c₂ c₃ : R) (q : ℍ₃[R,1,c₂,c₃]) :
    toQuaternionAlgebraEquiv c₂ c₃ q = ⟨q.re, q.im₁, q.im₂, q.im₃⟩ := by rfl

@[simp, grind =]
theorem toQuaternionAlgebraEquiv_symm_apply (c₂ c₃ : R)
    (q : QuaternionAlgebra R (-c₂) 0 (-c₃)) :
    (toQuaternionAlgebraEquiv c₂ c₃).symm q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by rfl

theorem toQuaternionAlgebraEquiv_star (c₂ c₃ : R) (q : ℍ₃[R,1,c₂,c₃]) :
    toQuaternionAlgebraEquiv c₂ c₃ (star q) = star (toQuaternionAlgebraEquiv c₂ c₃ q) := by
  ext <;> simp

/-- Compatibility of `toQuaternionAlgebraEquiv` with `QuaternionAlgebra.normForm`. -/
theorem toQuaternionAlgebraEquiv_normForm (c₂ c₃ : R) (q : ℍ₃[R,1,c₂,c₃]) :
    QuaternionAlgebra.normForm (-c₂) 0 (-c₃) (toQuaternionAlgebraEquiv c₂ c₃ q) =
      normForm 1 c₂ c₃ q := by
  rw [QuaternionAlgebra.normForm_apply_coordinates, normForm_apply]
  simp only [toQuaternionAlgebraEquiv_apply]
  ring

/-- Specialization `ℍ₃[R,1,1,1] ≃ₐ[R] Quaternion R` (`ℍ[R]`, Hamilton's quaternions). -/
def toHamiltonEquiv : ℍ₃[R,1,1,1] ≃ₐ[R] Quaternion R :=
  toQuaternionAlgebraEquiv 1 1

@[simp, grind =]
theorem toHamiltonEquiv_apply (q : ℍ₃[R,1,1,1]) :
    toHamiltonEquiv q = ⟨q.re, q.im₁, q.im₂, q.im₃⟩ := by rfl

@[simp, grind =]
theorem toHamiltonEquiv_symm_apply (q : Quaternion R) :
    toHamiltonEquiv.symm q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by rfl

theorem toHamiltonEquiv_star (q : ℍ₃[R,1,1,1]) :
    toHamiltonEquiv (star q) = star (toHamiltonEquiv q) :=
  toQuaternionAlgebraEquiv_star 1 1 q

/-- Compatibility of `toHamiltonEquiv` with `Quaternion.normSq`. -/
theorem toHamiltonEquiv_normSq (q : ℍ₃[R,1,1,1]) :
    Quaternion.normSq (toHamiltonEquiv q) = normForm 1 1 1 q := by
  rw [Quaternion.normSq_eq_normForm]; exact toQuaternionAlgebraEquiv_normForm 1 1 q

/-- Specialization `ℍ₃[R,1,1,-1] ≃ₐ[R] SplitQuaternion R` (Cockle's split quaternions). -/
def toSplitQuaternionEquiv : ℍ₃[R,1,1,-1] ≃ₐ[R] SplitQuaternion R where
  toFun q := ⟨q.re, q.im₁, q.im₂, q.im₃⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem toSplitQuaternionEquiv_apply (q : ℍ₃[R,1,1,-1]) :
    toSplitQuaternionEquiv q = ⟨q.re, q.im₁, q.im₂, q.im₃⟩ := by rfl

@[simp, grind =]
theorem toSplitQuaternionEquiv_symm_apply (q : SplitQuaternion R) :
    toSplitQuaternionEquiv.symm q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by rfl

theorem toSplitQuaternionEquiv_star (q : ℍ₃[R,1,1,-1]) :
    toSplitQuaternionEquiv (star q) = star (toSplitQuaternionEquiv q) := by ext <;> simp

/-- Specialization `ℍ₃[R,1,1,0] ≃ₐ[R] QuaternionAlgebra R (-1) 0 0` (semi-quaternions). -/
def semiQuaternionEquiv : ℍ₃[R,1,1,0] ≃ₐ[R] QuaternionAlgebra R (-1) 0 0 where
  toFun q := ⟨q.re, q.im₁, q.im₂, q.im₃⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem semiQuaternionEquiv_apply (q : ℍ₃[R,1,1,0]) :
    semiQuaternionEquiv q = ⟨q.re, q.im₁, q.im₂, q.im₃⟩ := by rfl

theorem semiQuaternionEquiv_star (q : ℍ₃[R,1,1,0]) :
    semiQuaternionEquiv (star q) = star (semiQuaternionEquiv q) := by ext <;> simp

/-- Specialization `ℍ₃[R,1,-1,0] ≃ₐ[R] QuaternionAlgebra R 1 0 0` (split semi-quaternions). -/
def splitSemiQuaternionEquiv : ℍ₃[R,1,-1,0] ≃ₐ[R] QuaternionAlgebra R 1 0 0 where
  toFun q := ⟨q.re, q.im₁, q.im₂, q.im₃⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem splitSemiQuaternionEquiv_apply (q : ℍ₃[R,1,-1,0]) :
    splitSemiQuaternionEquiv q = ⟨q.re, q.im₁, q.im₂, q.im₃⟩ := by rfl

theorem splitSemiQuaternionEquiv_star (q : ℍ₃[R,1,-1,0]) :
    splitSemiQuaternionEquiv (star q) = star (splitSemiQuaternionEquiv q) := by ext <;> simp

end Specializations

/-! ### 5. Product topology and coordinatewise summability -/

section Topology

section GeneralTopology

variable {R : Type*} [TopologicalSpace R] {c₁ c₂ c₃ : R}

/-- Product topology on `ℍ₃[R,c₁,c₂,c₃]` induced by `equivTuple : ℍ₃[R,c₁,c₂,c₃] ≃ (Fin 4 → R)`. -/
instance instTopologicalSpace : TopologicalSpace ℍ₃[R,c₁,c₂,c₃] :=
  TopologicalSpace.induced (equivTuple c₁ c₂ c₃) inferInstance

theorem isInducing_equivTuple : Topology.IsInducing (equivTuple c₁ c₂ c₃) := ⟨rfl⟩

theorem isEmbedding_equivTuple : Topology.IsEmbedding (equivTuple c₁ c₂ c₃) :=
  ⟨isInducing_equivTuple, (equivTuple c₁ c₂ c₃).injective⟩

@[continuity, fun_prop]
theorem continuous_equivTuple : Continuous (equivTuple c₁ c₂ c₃) := continuous_induced_dom

@[continuity, fun_prop]
theorem continuous_equivTuple_symm : Continuous (equivTuple c₁ c₂ c₃).symm :=
  continuous_induced_rng.mpr (by simpa using continuous_id)

@[continuity, fun_prop]
theorem continuous_re : Continuous (re : ℍ₃[R,c₁,c₂,c₃] → R) :=
  (continuous_apply 0).comp continuous_equivTuple

@[continuity, fun_prop]
theorem continuous_im₁ : Continuous (im₁ : ℍ₃[R,c₁,c₂,c₃] → R) :=
  (continuous_apply 1).comp continuous_equivTuple

@[continuity, fun_prop]
theorem continuous_im₂ : Continuous (im₂ : ℍ₃[R,c₁,c₂,c₃] → R) :=
  (continuous_apply 2).comp continuous_equivTuple

@[continuity, fun_prop]
theorem continuous_im₃ : Continuous (im₃ : ℍ₃[R,c₁,c₂,c₃] → R) :=
  (continuous_apply 3).comp continuous_equivTuple

/-- Continuity into `ℍ₃[R,c₁,c₂,c₃]` is equivalent to continuity of the four coordinates. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ℍ₃[R,c₁,c₂,c₃]} :
    Continuous f ↔
      Continuous (fun x ↦ (f x).re) ∧ Continuous (fun x ↦ (f x).im₁) ∧
        Continuous (fun x ↦ (f x).im₂) ∧ Continuous (fun x ↦ (f x).im₃) := by
  rw [isInducing_equivTuple.continuous_iff, continuous_pi_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

@[continuity, fun_prop]
theorem continuous_mk :
    Continuous (fun p : R × R × R × R ↦ (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : ℍ₃[R,c₁,c₂,c₃])) :=
  continuous_iff.mpr ⟨continuous_fst, continuous_fst.comp continuous_snd,
    continuous_fst.comp (continuous_snd.comp continuous_snd),
    continuous_snd.comp (continuous_snd.comp continuous_snd)⟩

instance instT2Space [T2Space R] : T2Space ℍ₃[R,c₁,c₂,c₃] := isEmbedding_equivTuple.t2Space

end GeneralTopology

section TopologicalAlgebra

variable {R : Type*} [CommRing R] [TopologicalSpace R] {c₁ c₂ c₃ : R}

instance instContinuousStar [ContinuousNeg R] : ContinuousStar ℍ₃[R,c₁,c₂,c₃] where
  continuous_star := continuous_iff.mpr
    ⟨continuous_re, continuous_neg.comp continuous_im₁,
     continuous_neg.comp continuous_im₂, continuous_neg.comp continuous_im₃⟩

instance instIsTopologicalAddGroup [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup ℍ₃[R,c₁,c₂,c₃] where
  continuous_add := continuous_iff.mpr
    ⟨continuous_re.fst'.add continuous_re.snd', continuous_im₁.fst'.add continuous_im₁.snd',
     continuous_im₂.fst'.add continuous_im₂.snd', continuous_im₃.fst'.add continuous_im₃.snd'⟩
  continuous_neg := continuous_iff.mpr
    ⟨continuous_neg.comp continuous_re, continuous_neg.comp continuous_im₁,
     continuous_neg.comp continuous_im₂, continuous_neg.comp continuous_im₃⟩

instance instIsTopologicalRing [IsTopologicalRing R] : IsTopologicalRing ℍ₃[R,c₁,c₂,c₃] :=
  IsTopologicalSemiring.toIsTopologicalRing
    { continuous_add := continuous_iff.mpr
        ⟨continuous_re.fst'.add continuous_re.snd', continuous_im₁.fst'.add continuous_im₁.snd',
         continuous_im₂.fst'.add continuous_im₂.snd', continuous_im₃.fst'.add continuous_im₃.snd'⟩
      continuous_mul := continuous_iff.mpr
        ⟨by simp only [re_mul]; fun_prop, by simp only [im₁_mul]; fun_prop,
         by simp only [im₂_mul]; fun_prop, by simp only [im₃_mul]; fun_prop⟩ }

instance instContinuousSMul [IsTopologicalRing R] : ContinuousSMul R ℍ₃[R,c₁,c₂,c₃] where
  continuous_smul := continuous_iff.mpr
    ⟨continuous_fst.mul (continuous_re.comp continuous_snd),
     continuous_fst.mul (continuous_im₁.comp continuous_snd),
     continuous_fst.mul (continuous_im₂.comp continuous_snd),
     continuous_fst.mul (continuous_im₃.comp continuous_snd)⟩

/-- Continuous `R`-linear equivalence `ℍ₃[R,c₁,c₂,c₃] ≃L[R] (Fin 4 → R)`. -/
def continuousLinearEquivTuple (c₁ c₂ c₃ : R) : ℍ₃[R,c₁,c₂,c₃] ≃L[R] (Fin 4 → R) where
  toLinearEquiv := linearEquivTuple c₁ c₂ c₃
  continuous_toFun := continuous_equivTuple
  continuous_invFun := continuous_equivTuple_symm

@[simp]
theorem continuousLinearEquivTuple_apply (c₁ c₂ c₃ : R) (q : ℍ₃[R,c₁,c₂,c₃]) :
    continuousLinearEquivTuple c₁ c₂ c₃ q = ![q.re, q.im₁, q.im₂, q.im₃] := by rfl

@[simp]
theorem continuousLinearEquivTuple_symm_apply (c₁ c₂ c₃ : R) (v : Fin 4 → R) :
    (continuousLinearEquivTuple c₁ c₂ c₃).symm v = ⟨v 0, v 1, v 2, v 3⟩ := by rfl

/-- Coordinatewise characterization of unconditional `HasSum` in `ℍ₃[R,c₁,c₂,c₃]`. -/
theorem hasSum_iff {α : Type*} (f : α → ℍ₃[R,c₁,c₂,c₃]) (q : ℍ₃[R,c₁,c₂,c₃]) :
    HasSum f q ↔
      HasSum (fun a ↦ (f a).re) q.re ∧ HasSum (fun a ↦ (f a).im₁) q.im₁ ∧
        HasSum (fun a ↦ (f a).im₂) q.im₂ ∧ HasSum (fun a ↦ (f a).im₃) q.im₃ := by
  rw [← (continuousLinearEquivTuple c₁ c₂ c₃).hasSum', Pi.hasSum]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

/-- Coordinatewise characterization of `Summable` in `ℍ₃[R,c₁,c₂,c₃]`. -/
theorem summable_iff {α : Type*} (f : α → ℍ₃[R,c₁,c₂,c₃]) :
    Summable f ↔
      Summable (fun a ↦ (f a).re) ∧ Summable (fun a ↦ (f a).im₁) ∧
        Summable (fun a ↦ (f a).im₂) ∧ Summable (fun a ↦ (f a).im₃) := by
  rw [← (continuousLinearEquivTuple c₁ c₂ c₃).summable, Pi.summable]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

@[simp]
theorem tsum_re {α : Type*} [T2Space R] {f : α → ℍ₃[R,c₁,c₂,c₃]}
    (hf : Summable f) : (∑' a, f a).re = ∑' a, (f a).re :=
  ((hasSum_iff f (∑' a, f a)).mp hf.hasSum).1.tsum_eq.symm

@[simp]
theorem tsum_im₁ {α : Type*} [T2Space R] {f : α → ℍ₃[R,c₁,c₂,c₃]}
    (hf : Summable f) : (∑' a, f a).im₁ = ∑' a, (f a).im₁ :=
  ((hasSum_iff f (∑' a, f a)).mp hf.hasSum).2.1.tsum_eq.symm

@[simp]
theorem tsum_im₂ {α : Type*} [T2Space R] {f : α → ℍ₃[R,c₁,c₂,c₃]}
    (hf : Summable f) : (∑' a, f a).im₂ = ∑' a, (f a).im₂ :=
  ((hasSum_iff f (∑' a, f a)).mp hf.hasSum).2.2.1.tsum_eq.symm

@[simp]
theorem tsum_im₃ {α : Type*} [T2Space R] {f : α → ℍ₃[R,c₁,c₂,c₃]}
    (hf : Summable f) : (∑' a, f a).im₃ = ∑' a, (f a).im₃ :=
  ((hasSum_iff f (∑' a, f a)).mp hf.hasSum).2.2.2.tsum_eq.symm

end TopologicalAlgebra

end Topology

/-! ### 6. Commutativity criterion, degenerate/split witnesses, and real anisotropy -/

section Benchmarks

/-- Exact commutativity criterion over any commutative ring `R`: multiplication on
`ℍ₃[R,c₁,c₂,c₃]` is commutative iff `2 • c₁ = 0 ∧ 2 • c₂ = 0 ∧ 2 • c₃ = 0`. -/
theorem mul_comm_iff {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} :
    (∀ p q : ℍ₃[R,c₁,c₂,c₃], p * q = q * p) ↔
      2 • c₁ = 0 ∧ 2 • c₂ = 0 ∧ 2 • c₃ = 0 := by
  simp only [two_smul]
  refine ⟨fun hcomm ↦ ?_, fun ⟨h1, h2, h3⟩ p q ↦ ?_⟩
  · have h1 := congrArg im₃ (hcomm e₁ e₂)
    have h2 := congrArg im₂ (hcomm e₃ e₁)
    have h3 := congrArg im₁ (hcomm e₂ e₃)
    simp only [e₁_mul_e₂, e₂_mul_e₁, e₃_mul_e₁, e₁_mul_e₃, e₂_mul_e₃, e₃_mul_e₂,
      im₃_neg, im₂_neg, im₁_neg, im₃_smul, im₂_smul, im₁_smul, im₃_e₃, im₂_e₂, im₁_e₁,
      smul_eq_mul, mul_one] at h1 h2 h3
    exact ⟨eq_neg_iff_add_eq_zero.mp h1, eq_neg_iff_add_eq_zero.mp h2,
      eq_neg_iff_add_eq_zero.mp h3⟩
  · ext
    · simp; ring
    · simp; linear_combination (p.im₂ * q.im₃ - p.im₃ * q.im₂) * h3
    · simp; linear_combination -(p.im₁ * q.im₃ - p.im₃ * q.im₁) * h2
    · simp; linear_combination (p.im₁ * q.im₂ - p.im₂ * q.im₁) * h1

/-- When `2` is invertible in `R` and at least one parameter `c₁, c₂, c₃` is nonzero,
`ℍ₃[R,c₁,c₂,c₃]` is noncommutative. -/
theorem exists_mul_comm_ne_of_ne_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    {c₁ c₂ c₃ : R} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    ∃ p q : ℍ₃[R,c₁,c₂,c₃], p * q ≠ q * p := by
  by_contra! hcomm
  obtain ⟨h1, h2, h3⟩ := mul_comm_iff.mp hcomm
  have hz : ∀ x : R, 2 • x = 0 → x = 0 := fun x hx ↦ by
    rw [nsmul_eq_mul, Nat.cast_ofNat] at hx
    simpa [invOf_mul_cancel_left] using congrArg (⅟(2 : R) * ·) hx
  rcases hc with h | h | h
  · exact h (hz c₁ h1)
  · exact h (hz c₂ h2)
  · exact h (hz c₃ h3)

private theorem grassmann_int_witness :
    (e₁ : ℍ₃[ℤ,0,0,1]) ^ 2 = 0 ∧ (e₂ : ℍ₃[ℤ,0,0,1]) ^ 2 = 0 ∧
      (e₃ : ℍ₃[ℤ,0,0,1]) ^ 2 = 0 ∧
      (e₂ : ℍ₃[ℤ,0,0,1]) * e₃ = e₁ ∧ (e₁ : ℍ₃[ℤ,0,0,1]) ≠ 0 ∧
      (e₂ : ℍ₃[ℤ,0,0,1]) * e₃ ≠ e₃ * e₂ := by
  refine ⟨by simp [e₁_sq], by simp [e₂_sq], by simp [e₃_sq], by simp, ?_, ?_⟩
  · intro h; have := congrArg im₁ h; simp at this
  · intro h; have := congrArg im₁ h; simp at this

private theorem split_int_zero_divisor_witness :
    (1 + (e₂ : ℍ₃[ℤ,1,1,-1])) ≠ 0 ∧ (1 - (e₂ : ℍ₃[ℤ,1,1,-1])) ≠ 0 ∧
      normForm 1 1 (-1) (1 + (e₂ : ℍ₃[ℤ,1,1,-1])) = 0 ∧
      (1 + (e₂ : ℍ₃[ℤ,1,1,-1])) * (1 - e₂) = 0 := by
  refine ⟨?_, ?_, by simp [normForm_apply], by ext <;> simp⟩
  · intro h; have := congrArg re h; simp at this
  · intro h; have := congrArg re h; simp at this

/-- For positive real parameters `0 < c₁, c₂, c₃`, `normForm c₁ c₂ c₃ q` is nonnegative. -/
theorem normForm_nonneg_of_pos {c₁ c₂ c₃ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (q : ℍ₃[ℝ,c₁,c₂,c₃]) : 0 ≤ normForm c₁ c₂ c₃ q := by
  rw [normForm_apply]; positivity

/-- Anisotropy of `normForm c₁ c₂ c₃` on `ℍ₃[ℝ,c₁,c₂,c₃]` for `0 < c₁, c₂, c₃`:
`normForm c₁ c₂ c₃ q = 0 ↔ q = 0`. -/
theorem normForm_eq_zero_iff_of_pos {c₁ c₂ c₃ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    {q : ℍ₃[ℝ,c₁,c₂,c₃]} : normForm c₁ c₂ c₃ q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [normForm_apply] at h
  have n0 : 0 ≤ q.re ^ 2 := sq_nonneg q.re
  have n1 : 0 ≤ c₁ * c₂ * q.im₁ ^ 2 := mul_nonneg (mul_pos h₁ h₂).le (sq_nonneg q.im₁)
  have n2 : 0 ≤ c₁ * c₃ * q.im₂ ^ 2 := mul_nonneg (mul_pos h₁ h₃).le (sq_nonneg q.im₂)
  have n3 : 0 ≤ c₂ * c₃ * q.im₃ ^ 2 := mul_nonneg (mul_pos h₂ h₃).le (sq_nonneg q.im₃)
  have z0 : q.re ^ 2 = 0 := by linarith
  have z1 : q.im₁ ^ 2 = 0 := (mul_eq_zero.mp (by linarith : c₁ * c₂ * q.im₁ ^ 2 = 0)).resolve_left
    (mul_pos h₁ h₂).ne'
  have z2 : q.im₂ ^ 2 = 0 := (mul_eq_zero.mp (by linarith : c₁ * c₃ * q.im₂ ^ 2 = 0)).resolve_left
    (mul_pos h₁ h₃).ne'
  have z3 : q.im₃ ^ 2 = 0 := (mul_eq_zero.mp (by linarith : c₂ * c₃ * q.im₃ ^ 2 = 0)).resolve_left
    (mul_pos h₂ h₃).ne'
  ext
  · exact sq_eq_zero_iff.mp z0
  · exact sq_eq_zero_iff.mp z1
  · exact sq_eq_zero_iff.mp z2
  · exact sq_eq_zero_iff.mp z3

/-- Positive-parameter real division-algebra property: for `0 < c₁, c₂, c₃`, an element
`q : ℍ₃[ℝ,c₁,c₂,c₃]` is a unit iff `q ≠ 0`. -/
theorem isUnit_iff_ne_zero_of_pos {c₁ c₂ c₃ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    {q : ℍ₃[ℝ,c₁,c₂,c₃]} : IsUnit q ↔ q ≠ 0 := by
  rw [isUnit_iff_isUnit_normForm, isUnit_iff_ne_zero, not_iff_not]
  exact normForm_eq_zero_iff_of_pos h₁ h₂ h₃

end Benchmarks

end ThreeParamQuaternion

end PaperLib
