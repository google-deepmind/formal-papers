module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Matrix.Basic

/-!
# Fine's Non-Unital Non-Commutative Ring of Order 4

Fine's ring $E$ (Fine 1993; Shi, Wu, and Solé 2022; Alahmadi, Melaibari, and Solé 2023) is the
unique non-unital, non-commutative ring of order $4$. As an additive group it is the elementary
abelian $2$-group $(\mathbb{Z}/2\mathbb{Z})^2$, carrying a natural $(\mathbb{Z}/2\mathbb{Z})$-
vector-space structure with distinguished generators $\kappa = (1, 0)$, $\tau = (1, 1)$, and
$\zeta = (0, 1)$ satisfying $\kappa + \zeta = \tau$, $\kappa^2 = \kappa$, $\tau^2 = \tau$,
$\kappa \tau = \kappa$, $\tau \kappa = \tau$, $\zeta \kappa = \zeta \tau = \zeta$, and
$\kappa \zeta = \tau \zeta = \zeta^2 = 0$. Equivalently, multiplication satisfies
$x y = \pi(y) \cdot x$, where $\pi : E \to \mathbb{Z}/2\mathbb{Z}$ is the residue projection onto
the first coordinate.

This module defines `InformationTheory.Coding.FineRingE` as a two-coordinate structure over
`ZMod 2`, equips it with `NonUnitalRing`, `Module (ZMod 2)`, `Fintype`, and `Nontrivial` instances,
and develops the residue homomorphism `pi`, torsion projection `zetaPart`, $\zeta$-adic
decomposition, non-commutativity and non-unitality witnesses, universe-polymorphic vector lifts
and projections (`piVec`, `zetaPartVec`, `kappaVec`, `zetaVec`), Euclidean dot-product
decomposition, and matrix lifts (`kappaMatrix`, `piMatrix`).

## Main declarations

* `InformationTheory.Coding.FineRingE`: Fine's non-unital non-commutative ring of order $4$.
* `InformationTheory.Coding.FineRingE.kappa`, `InformationTheory.Coding.FineRingE.tau`,
  `InformationTheory.Coding.FineRingE.zeta`: the three nonzero elements of `FineRingE`.
* `InformationTheory.Coding.FineRingE.card_fineRingE`: cardinality `Fintype.card FineRingE = 4`.
* `InformationTheory.Coding.FineRingE.pi`, `InformationTheory.Coding.FineRingE.zetaPart`:
  residue non-unital ring homomorphism onto `ZMod 2` and additive torsion projection.
* `InformationTheory.Coding.FineRingE.mul_eq_smul_pi`,
  `InformationTheory.Coding.FineRingE.zeta_adic_decomp`,
  `InformationTheory.Coding.FineRingE.eq_zero_or_kappa_or_tau_or_zeta`: multiplication law,
  $\zeta$-adic decomposition, and exhaustion of elements.
* `InformationTheory.Coding.FineRingE.not_commutative`,
  `InformationTheory.Coding.FineRingE.no_left_identity`,
  `InformationTheory.Coding.FineRingE.not_exists_twoSided_identity`: structural non-commutativity
  and non-unitality of `FineRingE`.
* `InformationTheory.Coding.FineRingE.piVec`, `InformationTheory.Coding.FineRingE.zetaPartVec`,
  `InformationTheory.Coding.FineRingE.kappaVec`, `InformationTheory.Coding.FineRingE.zetaVec`:
  coordinatewise vector projections and embeddings over `ZMod 2`.
* `InformationTheory.Coding.FineRingE.dotProduct_eq_kappa_add_zeta`,
  `InformationTheory.Coding.FineRingE.dotProduct_eq_zero_iff`: Euclidean dot-product decomposition
  and orthogonality criterion over `FineRingE`.
* `InformationTheory.Coding.FineRingE.kappaMatrix`,
  `InformationTheory.Coding.FineRingE.piMatrix`: matrix lifts and projections between `ZMod 2`
  and `FineRingE`.

## References

* Anup Kushwaha, Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring*,
  arXiv:2512.12335 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InformationTheory.Coding

/-- Fine's non-unital non-commutative ring $E$ of order $4$, represented in $\zeta$-adic
coordinates `x = x.res • kappa + x.tor • zeta` over `ZMod 2`. -/
@[ext]
structure FineRingE where
  /-- Residue-field (`ZMod 2`) coordinate along `kappa`. -/
  res : ZMod 2
  /-- Nilpotent (`zeta`) torsion coordinate. -/
  tor : ZMod 2
  deriving DecidableEq

namespace FineRingE

open scoped Matrix

/-- Equivalence between `FineRingE` and `ZMod 2 × ZMod 2`. -/
def equivProd : FineRingE ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.res, x.tor)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero element of `FineRingE`. -/
instance instZeroFineRingE : Zero FineRingE :=
  ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition on `FineRingE`. -/
instance instAddFineRingE : Add FineRingE :=
  ⟨fun x y ↦ ⟨x.res + y.res, x.tor + y.tor⟩⟩

/-- Coordinatewise negation on `FineRingE`. -/
instance instNegFineRingE : Neg FineRingE :=
  ⟨fun x ↦ ⟨-x.res, -x.tor⟩⟩

/-- Coordinatewise subtraction on `FineRingE`. -/
instance instSubFineRingE : Sub FineRingE :=
  ⟨fun x y ↦ ⟨x.res - y.res, x.tor - y.tor⟩⟩

/-- Multiplication on `FineRingE`, given by `x * y = y.res • x`. -/
instance instMulFineRingE : Mul FineRingE :=
  ⟨fun x y ↦ ⟨x.res * y.res, x.tor * y.res⟩⟩

/-- Natural-number scalar multiplication on `FineRingE`. -/
instance instNSMulFineRingE : SMul ℕ FineRingE :=
  ⟨fun n x ↦ ⟨n • x.res, n • x.tor⟩⟩

/-- Integer scalar multiplication on `FineRingE`. -/
instance instZSMulFineRingE : SMul ℤ FineRingE :=
  ⟨fun z x ↦ ⟨z • x.res, z • x.tor⟩⟩

/-- Scalar multiplication by `ZMod 2` on `FineRingE`. -/
instance instSMulZMod2FineRingE : SMul (ZMod 2) FineRingE :=
  ⟨fun c x ↦ ⟨c * x.res, c * x.tor⟩⟩

/-- `FineRingE` forms a non-unital associative ring. -/
instance instNonUnitalRingFineRingE : NonUnitalRing FineRingE where
  add := (· + ·)
  add_assoc a b c := FineRingE.ext (add_assoc a.res b.res c.res) (add_assoc a.tor b.tor c.tor)
  zero := 0
  zero_add a := FineRingE.ext (zero_add a.res) (zero_add a.tor)
  add_zero a := FineRingE.ext (add_zero a.res) (add_zero a.tor)
  nsmul := (· • ·)
  nsmul_zero a := FineRingE.ext (zero_nsmul a.res) (zero_nsmul a.tor)
  nsmul_succ n a := FineRingE.ext (succ_nsmul a.res n) (succ_nsmul a.tor n)
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b :=
    FineRingE.ext (sub_eq_add_neg a.res b.res) (sub_eq_add_neg a.tor b.tor)
  zsmul := (· • ·)
  zsmul_zero' a := FineRingE.ext (zero_zsmul a.res) (zero_zsmul a.tor)
  zsmul_succ' n a :=
    FineRingE.ext (SubNegMonoid.zsmul_succ' n a.res) (SubNegMonoid.zsmul_succ' n a.tor)
  zsmul_neg' n a :=
    FineRingE.ext (negSucc_zsmul a.res n) (negSucc_zsmul a.tor n)
  neg_add_cancel a := FineRingE.ext (neg_add_cancel a.res) (neg_add_cancel a.tor)
  add_comm a b := FineRingE.ext (add_comm a.res b.res) (add_comm a.tor b.tor)
  mul := (· * ·)
  left_distrib a b c := FineRingE.ext (mul_add a.res b.res c.res) (mul_add a.tor b.res c.res)
  right_distrib a b c := FineRingE.ext (add_mul a.res b.res c.res) (add_mul a.tor b.tor c.res)
  zero_mul a := FineRingE.ext (zero_mul a.res) (zero_mul a.res)
  mul_zero a := FineRingE.ext (mul_zero a.res) (mul_zero a.tor)
  mul_assoc a b c := FineRingE.ext (mul_assoc a.res b.res c.res) (mul_assoc a.tor b.res c.res)

/-- `FineRingE` is a vector space over `ZMod 2`. -/
instance instModuleZMod2FineRingE : Module (ZMod 2) FineRingE where
  one_smul a := FineRingE.ext (one_mul a.res) (one_mul a.tor)
  mul_smul r s a := FineRingE.ext (mul_assoc r s a.res) (mul_assoc r s a.tor)
  smul_zero r := FineRingE.ext (mul_zero r) (mul_zero r)
  smul_add r a b := FineRingE.ext (mul_add r a.res b.res) (mul_add r a.tor b.tor)
  add_smul r s a := FineRingE.ext (add_mul r s a.res) (add_mul r s a.tor)
  zero_smul a := FineRingE.ext (zero_mul a.res) (zero_mul a.tor)

/-- Left scalar action of `ZMod 2` associates with multiplication on `FineRingE`. -/
instance instIsScalarTowerZMod2FineRingE : IsScalarTower (ZMod 2) FineRingE FineRingE where
  smul_assoc r a b := FineRingE.ext (mul_assoc r a.res b.res) (mul_assoc r a.tor b.res)

/-- Right multiplication by `FineRingE` commutes with scalar multiplication by `ZMod 2`. -/
instance instSMulCommClassZMod2FineRingE : SMulCommClass (ZMod 2) FineRingE FineRingE where
  smul_comm r a b := FineRingE.ext (mul_left_comm r a.res b.res) (mul_left_comm r a.tor b.res)

/-- `FineRingE` is finite, inheriting finiteness from `ZMod 2 × ZMod 2`. -/
instance instFintypeFineRingE : Fintype FineRingE :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) equivProd.symm

/-- The idempotent element `kappa = (1, 0)` in `FineRingE`. -/
def kappa : FineRingE := ⟨1, 0⟩

/-- The idempotent element `tau = (1, 1) = kappa + zeta` in `FineRingE`. -/
def tau : FineRingE := ⟨1, 1⟩

/-- The nilpotent element `zeta = (0, 1) = kappa + tau` in `FineRingE`. -/
def zeta : FineRingE := ⟨0, 1⟩

/-- `FineRingE` is nontrivial since `kappa ≠ 0`. -/
instance instNontrivialFineRingE : Nontrivial FineRingE :=
  ⟨⟨kappa, 0, by decide⟩⟩

/-- Residue non-unital ring homomorphism `pi : FineRingE →ₙ+* ZMod 2`, extracting `x.res`. -/
def pi : FineRingE →ₙ+* ZMod 2 where
  toFun x := x.res
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Additive torsion projection `zetaPart : FineRingE →+ ZMod 2`, extracting `x.tor`. -/
def zetaPart : FineRingE →+ ZMod 2 where
  toFun x := x.tor
  map_zero' := rfl
  map_add' _ _ := rfl

section VectorsAndMatrices

variable {ρ ι : Type*}

/-- Coordinatewise residue projection `piVec x i = (x i).res`. -/
def piVec (x : ι → FineRingE) : ι → ZMod 2 :=
  fun i ↦ (x i).res

/-- Coordinatewise torsion projection `zetaPartVec x i = (x i).tor`. -/
def zetaPartVec (x : ι → FineRingE) : ι → ZMod 2 :=
  fun i ↦ (x i).tor

/-- Embedding of binary vectors into `FineRingE`-vectors along `kappa`. -/
def kappaVec (u : ι → ZMod 2) : ι → FineRingE :=
  fun i ↦ u i • kappa

/-- Embedding of binary vectors into `FineRingE`-vectors along `zeta`. -/
def zetaVec (v : ι → ZMod 2) : ι → FineRingE :=
  fun i ↦ v i • zeta

/-- Lift of a binary matrix to `FineRingE` along `kappa`. -/
def kappaMatrix (G : Matrix ρ ι (ZMod 2)) : Matrix ρ ι FineRingE :=
  G.map (· • kappa)

/-- Coordinatewise residue projection of a `FineRingE`-matrix to `ZMod 2`. -/
def piMatrix (G : Matrix ρ ι FineRingE) : Matrix ρ ι (ZMod 2) :=
  G.map pi

end VectorsAndMatrices

end FineRingE

end InformationTheory.Coding

end

public section

namespace InformationTheory.Coding.FineRingE

open scoped Matrix

/-! ### Coordinate projections and characteristic-2 laws -/

/-- Coordinatewise `res` projection of `0 : FineRingE`. -/
@[simp] theorem zero_res : (0 : FineRingE).res = 0 := rfl

/-- Coordinatewise `tor` projection of `0 : FineRingE`. -/
@[simp] theorem zero_tor : (0 : FineRingE).tor = 0 := rfl

/-- Coordinatewise `res` projection of addition in `FineRingE`. -/
@[simp] theorem add_res (x y : FineRingE) : (x + y).res = x.res + y.res := rfl

/-- Coordinatewise `tor` projection of addition in `FineRingE`. -/
@[simp] theorem add_tor (x y : FineRingE) : (x + y).tor = x.tor + y.tor := rfl

/-- Coordinatewise `res` projection of multiplication in `FineRingE`. -/
@[simp] theorem mul_res (x y : FineRingE) : (x * y).res = x.res * y.res := rfl

/-- Coordinatewise `tor` projection of multiplication in `FineRingE`. -/
@[simp] theorem mul_tor (x y : FineRingE) : (x * y).tor = x.tor * y.res := rfl

/-- Coordinatewise `res` projection of scalar multiplication by `ZMod 2`. -/
@[simp] theorem smul_res (c : ZMod 2) (x : FineRingE) : (c • x).res = c * x.res := rfl

/-- Coordinatewise `tor` projection of scalar multiplication by `ZMod 2`. -/
@[simp] theorem smul_tor (c : ZMod 2) (x : FineRingE) : (c • x).tor = c * x.tor := rfl

/-- Residue coordinate of `kappa`. -/
@[simp] theorem kappa_res : kappa.res = 1 := rfl

/-- Torsion coordinate of `kappa`. -/
@[simp] theorem kappa_tor : kappa.tor = 0 := rfl

/-- Residue coordinate of `tau`. -/
@[simp] theorem tau_res : tau.res = 1 := rfl

/-- Torsion coordinate of `tau`. -/
@[simp] theorem tau_tor : tau.tor = 1 := rfl

/-- Residue coordinate of `zeta`. -/
@[simp] theorem zeta_res : zeta.res = 0 := rfl

/-- Torsion coordinate of `zeta`. -/
@[simp] theorem zeta_tor : zeta.tor = 1 := rfl

/-- Evaluation of `pi` on `x : FineRingE`. -/
@[simp] theorem pi_apply (x : FineRingE) : pi x = x.res := rfl

/-- Evaluation of `zetaPart` on `x : FineRingE`. -/
@[simp] theorem zetaPart_apply (x : FineRingE) : zetaPart x = x.tor := rfl

/-- Evaluation of `equivProd` on `x : FineRingE`. -/
@[simp] theorem equivProd_apply (x : FineRingE) : equivProd x = (x.res, x.tor) := rfl

/-- Evaluation of `equivProd.symm` on `(r, t) : ZMod 2 × ZMod 2`. -/
@[simp] theorem equivProd_symm_apply (p : ZMod 2 × ZMod 2) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Every element of `FineRingE` equals its additive inverse. -/
@[simp] theorem neg_eq_self (x : FineRingE) : -x = x :=
  FineRingE.ext ((by decide : ∀ a : ZMod 2, -a = a) _)
    ((by decide : ∀ a : ZMod 2, -a = a) _)

/-- Every element of `FineRingE` has additive order dividing `2`. -/
@[simp] theorem add_self_eq_zero (x : FineRingE) : x + x = 0 :=
  FineRingE.ext ((by decide : ∀ a : ZMod 2, a + a = 0) _)
    ((by decide : ∀ a : ZMod 2, a + a = 0) _)

/-- Coordinatewise `res` of a negation in `FineRingE`. -/
theorem neg_res (x : FineRingE) : (-x).res = -x.res := rfl

/-- Coordinatewise `tor` of a negation in `FineRingE`. -/
theorem neg_tor (x : FineRingE) : (-x).tor = -x.tor := rfl

/-- Subtraction in `FineRingE` coincides with addition. -/
theorem sub_eq_add (x y : FineRingE) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self]

/-- Coordinatewise `res` of a difference in `FineRingE`. -/
theorem sub_res (x y : FineRingE) : (x - y).res = x.res - y.res := rfl

/-- Coordinatewise `tor` of a difference in `FineRingE`. -/
theorem sub_tor (x y : FineRingE) : (x - y).tor = x.tor - y.tor := rfl

/-- The cardinality of `FineRingE` is `4`. -/
theorem card_fineRingE : Fintype.card FineRingE = 4 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card]

/-- `pi` commutes with `ZMod 2`-scalar multiplication. -/
theorem pi_smul (c : ZMod 2) (x : FineRingE) : pi (c • x) = c * pi x := rfl

/-- `zetaPart` commutes with `ZMod 2`-scalar multiplication. -/
theorem zetaPart_smul (c : ZMod 2) (x : FineRingE) : zetaPart (c • x) = c * zetaPart x := rfl

/-- `pi` evaluates to `1` on `kappa`. -/
theorem pi_kappa : pi kappa = 1 := rfl

/-- `pi` evaluates to `1` on `tau`. -/
theorem pi_tau : pi tau = 1 := rfl

/-- `pi` evaluates to `0` on `zeta`. -/
theorem pi_zeta : pi zeta = 0 := rfl

/-- `zetaPart` evaluates to `0` on `kappa`. -/
theorem zetaPart_kappa : zetaPart kappa = 0 := rfl

/-- `zetaPart` evaluates to `1` on `tau`. -/
theorem zetaPart_tau : zetaPart tau = 1 := rfl

/-- `zetaPart` evaluates to `1` on `zeta`. -/
theorem zetaPart_zeta : zetaPart zeta = 1 := rfl

/-- The residue homomorphism `pi : FineRingE →ₙ+* ZMod 2` is surjective. -/
theorem pi_surjective : Function.Surjective pi :=
  fun r ↦ ⟨r • kappa, by simp⟩

/-- The torsion projection `zetaPart : FineRingE →+ ZMod 2` is surjective. -/
theorem zetaPart_surjective : Function.Surjective zetaPart :=
  fun t ↦ ⟨t • zeta, by simp⟩

/-! ### Addition, multiplication table, and $\zeta$-adic decomposition -/

/-- `kappa + tau = zeta` in `FineRingE`. -/
@[simp] theorem kappa_add_tau : kappa + tau = zeta := by decide

/-- `kappa + zeta = tau` in `FineRingE`. -/
@[simp] theorem kappa_add_zeta : kappa + zeta = tau := by decide

/-- `tau + zeta = kappa` in `FineRingE`. -/
@[simp] theorem tau_add_zeta : tau + zeta = kappa := by decide

/-- `tau + kappa = zeta` in `FineRingE`. -/
@[simp] theorem tau_add_kappa : tau + kappa = zeta := by decide

/-- `zeta + kappa = tau` in `FineRingE`. -/
@[simp] theorem zeta_add_kappa : zeta + kappa = tau := by decide

/-- `zeta + tau = kappa` in `FineRingE`. -/
@[simp] theorem zeta_add_tau : zeta + tau = kappa := by decide

/-- `kappa` is nonzero in `FineRingE`. -/
theorem kappa_ne_zero : kappa ≠ 0 := by decide

/-- `tau` is nonzero in `FineRingE`. -/
theorem tau_ne_zero : tau ≠ 0 := by decide

/-- `zeta` is nonzero in `FineRingE`. -/
theorem zeta_ne_zero : zeta ≠ 0 := by decide

/-- `kappa ≠ tau` in `FineRingE`. -/
theorem kappa_ne_tau : kappa ≠ tau := by decide

/-- `kappa ≠ zeta` in `FineRingE`. -/
theorem kappa_ne_zeta : kappa ≠ zeta := by decide

/-- `tau ≠ zeta` in `FineRingE`. -/
theorem tau_ne_zeta : tau ≠ zeta := by decide

/-- `kappa` is a right multiplicative identity on `FineRingE`. -/
@[simp] theorem mul_kappa (x : FineRingE) : x * kappa = x := by
  ext <;> simp

/-- `tau` is a right multiplicative identity on `FineRingE`. -/
@[simp] theorem mul_tau (x : FineRingE) : x * tau = x := by
  ext <;> simp

/-- `zeta` is a right absorbing element in `FineRingE`. -/
@[simp] theorem mul_zeta (x : FineRingE) : x * zeta = 0 := by
  ext <;> simp

/-- Multiplication in `FineRingE` is given by `x * y = y.res • x`. -/
theorem mul_eq_smul_pi (x y : FineRingE) : x * y = y.res • x := by
  ext <;> simp [mul_comm]

/-- Multiplication table entry `kappa * kappa = kappa`. -/
theorem kappa_mul_kappa : kappa * kappa = kappa := by simp

/-- Multiplication table entry `kappa * tau = kappa`. -/
theorem kappa_mul_tau : kappa * tau = kappa := by simp

/-- Multiplication table entry `kappa * zeta = 0`. -/
theorem kappa_mul_zeta : kappa * zeta = 0 := by simp

/-- Multiplication table entry `tau * kappa = tau`. -/
theorem tau_mul_kappa : tau * kappa = tau := by simp

/-- Multiplication table entry `tau * tau = tau`. -/
theorem tau_mul_tau : tau * tau = tau := by simp

/-- Multiplication table entry `tau * zeta = 0`. -/
theorem tau_mul_zeta : tau * zeta = 0 := by simp

/-- Multiplication table entry `zeta * kappa = zeta`. -/
theorem zeta_mul_kappa : zeta * kappa = zeta := by simp

/-- Multiplication table entry `zeta * tau = zeta`. -/
theorem zeta_mul_tau : zeta * tau = zeta := by simp

/-- Multiplication table entry `zeta * zeta = 0`. -/
theorem zeta_mul_zeta : zeta * zeta = 0 := by simp

/-- Left multiplication by `kappa` projects onto the `kappa`-component. -/
theorem kappa_mul (x : FineRingE) : kappa * x = x.res • kappa := by
  rw [mul_eq_smul_pi]

/-- Left multiplication by `tau` sends `x` to `x.res • tau`. -/
theorem tau_mul (x : FineRingE) : tau * x = x.res • tau := by
  rw [mul_eq_smul_pi]

/-- Left multiplication by `zeta` sends `x` to `x.res • zeta`. -/
theorem zeta_mul (x : FineRingE) : zeta * x = x.res • zeta := by
  rw [mul_eq_smul_pi]

/-- Every element `x` of `FineRingE` admits the $\zeta$-adic decomposition
`x.res • kappa + x.tor • zeta = x`. -/
theorem zeta_adic_decomp (x : FineRingE) : x.res • kappa + x.tor • zeta = x := by
  ext <;> simp

/-- Uniqueness of $\zeta$-adic coordinates in `FineRingE`. -/
theorem smul_kappa_add_smul_zeta_eq_zero_iff (r t : ZMod 2) :
    r • kappa + t • zeta = 0 ↔ r = 0 ∧ t = 0 := by
  rw [FineRingE.ext_iff]
  simp

/-- Exhaustion of the four elements of `FineRingE`. -/
theorem eq_zero_or_kappa_or_tau_or_zeta (x : FineRingE) :
    x = 0 ∨ x = kappa ∨ x = tau ∨ x = zeta := by
  rcases x with ⟨r, t⟩
  have hr : r = 0 ∨ r = 1 := by revert r; decide
  have ht : t = 0 ∨ t = 1 := by revert t; decide
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> decide

/-- `FineRingE` is non-commutative (`kappa * zeta ≠ zeta * kappa`). -/
theorem not_commutative : ∃ x y : FineRingE, x * y ≠ y * x :=
  ⟨kappa, zeta, by decide⟩

/-- `FineRingE` has no left multiplicative identity. -/
theorem no_left_identity : ¬ ∃ e : FineRingE, ∀ x : FineRingE, e * x = x := by
  rintro ⟨e, he⟩
  have h := he zeta
  have h0 : (e * zeta).tor = 0 := by simp
  rw [h, zeta_tor] at h0
  exact one_ne_zero h0

/-- `FineRingE` has no two-sided multiplicative identity. -/
theorem not_exists_twoSided_identity :
    ¬ ∃ e : FineRingE, (∀ x : FineRingE, e * x = x) ∧ (∀ x : FineRingE, x * e = x) :=
  fun ⟨e, hl, _⟩ ↦ no_left_identity ⟨e, hl⟩

/-- Characterization of the maximal ideal `ker pi = {0, zeta}` of `FineRingE`. -/
theorem pi_eq_zero_iff (x : FineRingE) : pi x = 0 ↔ x = 0 ∨ x = zeta := by
  rcases eq_zero_or_kappa_or_tau_or_zeta x with rfl | rfl | rfl | rfl <;> decide

/-- Characterization of zero products in `FineRingE`. -/
theorem mul_eq_zero_iff (x y : FineRingE) : x * y = 0 ↔ x = 0 ∨ pi y = 0 := by
  rcases eq_zero_or_kappa_or_tau_or_zeta x with rfl | rfl | rfl | rfl <;>
    rcases eq_zero_or_kappa_or_tau_or_zeta y with rfl | rfl | rfl | rfl <;> decide

/-- Characterization of idempotent elements in `FineRingE`. -/
theorem isIdempotentElem_iff (x : FineRingE) :
    IsIdempotentElem x ↔ x = 0 ∨ x = kappa ∨ x = tau := by
  dsimp [IsIdempotentElem]
  rcases eq_zero_or_kappa_or_tau_or_zeta x with rfl | rfl | rfl | rfl <;> decide

/-! ### Vector projections and lifts -/

section Vectors

variable {ι : Type*}

/-- Definitional unfolding of `FineRingE.piVec`. -/
theorem piVec_def : (piVec : (ι → FineRingE) → (ι → ZMod 2)) = fun x i ↦ (x i).res := rfl

/-- Definitional unfolding of `FineRingE.zetaPartVec`. -/
theorem zetaPartVec_def :
    (zetaPartVec : (ι → FineRingE) → (ι → ZMod 2)) = fun x i ↦ (x i).tor := rfl

/-- Definitional unfolding of `FineRingE.kappaVec`. -/
theorem kappaVec_def : (kappaVec : (ι → ZMod 2) → (ι → FineRingE)) = fun u i ↦ u i • kappa := rfl

/-- Definitional unfolding of `FineRingE.zetaVec`. -/
theorem zetaVec_def : (zetaVec : (ι → ZMod 2) → (ι → FineRingE)) = fun v i ↦ v i • zeta := rfl

@[simp] theorem piVec_apply (x : ι → FineRingE) (i : ι) : piVec x i = (x i).res := rfl

@[simp] theorem zetaPartVec_apply (x : ι → FineRingE) (i : ι) : zetaPartVec x i = (x i).tor := rfl

@[simp] theorem kappaVec_apply (u : ι → ZMod 2) (i : ι) : kappaVec u i = u i • kappa := rfl

@[simp] theorem zetaVec_apply (v : ι → ZMod 2) (i : ι) : zetaVec v i = v i • zeta := rfl

@[simp] theorem piVec_zero : piVec (0 : ι → FineRingE) = 0 := rfl

@[simp] theorem piVec_add (x y : ι → FineRingE) : piVec (x + y) = piVec x + piVec y := rfl

@[simp] theorem piVec_smul (c : ZMod 2) (x : ι → FineRingE) : piVec (c • x) = c • piVec x := rfl

/-- `piVec` commutes with subtraction. -/
theorem piVec_sub (x y : ι → FineRingE) : piVec (x - y) = piVec x - piVec y := rfl

@[simp] theorem zetaPartVec_zero : zetaPartVec (0 : ι → FineRingE) = 0 := rfl

@[simp] theorem zetaPartVec_add (x y : ι → FineRingE) :
    zetaPartVec (x + y) = zetaPartVec x + zetaPartVec y := rfl

@[simp] theorem zetaPartVec_smul (c : ZMod 2) (x : ι → FineRingE) :
    zetaPartVec (c • x) = c • zetaPartVec x := rfl

/-- `zetaPartVec` commutes with subtraction. -/
theorem zetaPartVec_sub (x y : ι → FineRingE) :
    zetaPartVec (x - y) = zetaPartVec x - zetaPartVec y := rfl

@[simp] theorem kappaVec_zero : kappaVec (0 : ι → ZMod 2) = 0 := by
  ext i <;> simp

@[simp] theorem kappaVec_add (u v : ι → ZMod 2) :
    kappaVec (u + v) = kappaVec u + kappaVec v := by
  ext i <;> simp

@[simp] theorem kappaVec_smul (c : ZMod 2) (u : ι → ZMod 2) :
    kappaVec (c • u) = c • kappaVec u := by
  ext i <;> simp

/-- `kappaVec` commutes with subtraction. -/
theorem kappaVec_sub (u v : ι → ZMod 2) : kappaVec (u - v) = kappaVec u - kappaVec v := by
  ext i <;> simp [sub_eq_add_neg]

@[simp] theorem zetaVec_zero : zetaVec (0 : ι → ZMod 2) = 0 := by
  ext i <;> simp

@[simp] theorem zetaVec_add (u v : ι → ZMod 2) :
    zetaVec (u + v) = zetaVec u + zetaVec v := by
  ext i <;> simp

@[simp] theorem zetaVec_smul (c : ZMod 2) (u : ι → ZMod 2) :
    zetaVec (c • u) = c • zetaVec u := by
  ext i <;> simp

/-- `zetaVec` commutes with subtraction. -/
theorem zetaVec_sub (u v : ι → ZMod 2) : zetaVec (u - v) = zetaVec u - zetaVec v := by
  ext i <;> simp [sub_eq_add_neg]

@[simp] theorem piVec_kappaVec (u : ι → ZMod 2) : piVec (kappaVec u) = u := by
  ext i; simp

@[simp] theorem piVec_zetaVec (v : ι → ZMod 2) : piVec (zetaVec v) = 0 := by
  ext i; simp

@[simp] theorem zetaPartVec_kappaVec (u : ι → ZMod 2) : zetaPartVec (kappaVec u) = 0 := by
  ext i; simp

@[simp] theorem zetaPartVec_zetaVec (v : ι → ZMod 2) : zetaPartVec (zetaVec v) = v := by
  ext i; simp

/-- `kappaVec` is injective. -/
theorem kappaVec_injective : Function.Injective (kappaVec : (ι → ZMod 2) → ι → FineRingE) := by
  intro u v h
  simpa using congrArg piVec h

/-- `zetaVec` is injective. -/
theorem zetaVec_injective : Function.Injective (zetaVec : (ι → ZMod 2) → ι → FineRingE) := by
  intro u v h
  simpa using congrArg zetaPartVec h

/-- Characterization of `kappaVec u = 0`. -/
@[simp] theorem kappaVec_eq_zero_iff (u : ι → ZMod 2) : kappaVec u = 0 ↔ u = 0 :=
  kappaVec_injective.eq_iff' kappaVec_zero

/-- Characterization of `zetaVec v = 0`. -/
@[simp] theorem zetaVec_eq_zero_iff (v : ι → ZMod 2) : zetaVec v = 0 ↔ v = 0 :=
  zetaVec_injective.eq_iff' zetaVec_zero

/-- Vector $\zeta$-adic decomposition in `ι → FineRingE`. -/
theorem kappaVec_add_zetaVec_eq (x : ι → FineRingE) :
    kappaVec (piVec x) + zetaVec (zetaPartVec x) = x := by
  ext i <;> simp

/-- Uniqueness of the vector $\zeta$-adic decomposition in `ι → FineRingE`. -/
theorem kappaVec_add_zetaVec_eq_zero_iff (u v : ι → ZMod 2) :
    kappaVec u + zetaVec v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg piVec h
    have h2 := congrArg zetaPartVec h
    simp only [piVec_add, piVec_kappaVec, piVec_zetaVec, add_zero, piVec_zero] at h1
    simp only [zetaPartVec_add, zetaPartVec_kappaVec, zetaPartVec_zetaVec, zero_add,
      zetaPartVec_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Left multiplication of a vector by `kappa` projects onto its `kappa`-component. -/
theorem kappa_mul_vec (x : ι → FineRingE) : (fun i ↦ kappa * x i) = kappaVec (piVec x) := by
  ext i <;> simp

/-- Left multiplication of a vector by `tau`. -/
theorem tau_mul_vec (x : ι → FineRingE) :
    (fun i ↦ tau * x i) = kappaVec (piVec x) + zetaVec (piVec x) := by
  ext i <;> simp

/-- Left multiplication of a vector by `zeta`. -/
theorem zeta_mul_vec (x : ι → FineRingE) : (fun i ↦ zeta * x i) = zetaVec (piVec x) := by
  ext i <;> simp

/-- Left scalar-vector multiplication formula `a * x i` in $\zeta$-adic form. -/
theorem mul_vec_eq_smul_kappa_add_smul_zeta (a : FineRingE) (x : ι → FineRingE) :
    (fun i ↦ a * x i) = a.res • kappaVec (piVec x) + a.tor • zetaVec (piVec x) := by
  ext i <;> simp

/-- Right multiplication of a vector by a scalar `a : FineRingE` is `a.res • x`. -/
theorem vec_mul_eq_smul (x : ι → FineRingE) (a : FineRingE) :
    (fun i ↦ x i * a) = a.res • x :=
  funext fun i ↦ mul_eq_smul_pi (x i) a

end Vectors

/-! ### Euclidean dot-product decomposition -/

section DotProduct

variable {ι : Type*} [Fintype ι]

/-- Residue coordinate of the Euclidean dot product over `FineRingE`. -/
theorem dotProduct_res (w z : ι → FineRingE) :
    (w ⬝ᵥ z).res = piVec w ⬝ᵥ piVec z := by
  rw [dotProduct, dotProduct, ← pi_apply, map_sum]
  simp

/-- Torsion coordinate of the Euclidean dot product over `FineRingE`. -/
theorem dotProduct_tor (w z : ι → FineRingE) :
    (w ⬝ᵥ z).tor = zetaPartVec w ⬝ᵥ piVec z := by
  rw [dotProduct, dotProduct, ← zetaPart_apply, map_sum]
  simp

/-- $\zeta$-adic decomposition of the Euclidean dot product `w ⬝ᵥ z` over `FineRingE`. -/
theorem dotProduct_eq_kappa_add_zeta (w z : ι → FineRingE) :
    w ⬝ᵥ z = (piVec w ⬝ᵥ piVec z) • kappa + (zetaPartVec w ⬝ᵥ piVec z) • zeta := by
  rw [← zeta_adic_decomp (w ⬝ᵥ z), dotProduct_res, dotProduct_tor]

/-- Orthogonality characterization for the Euclidean dot product over `FineRingE`. -/
theorem dotProduct_eq_zero_iff (w z : ι → FineRingE) :
    w ⬝ᵥ z = 0 ↔ piVec w ⬝ᵥ piVec z = 0 ∧ zetaPartVec w ⬝ᵥ piVec z = 0 := by
  rw [FineRingE.ext_iff, dotProduct_res, dotProduct_tor, zero_res, zero_tor]

/-- Dot product of a `kappa`-lifted binary vector with an arbitrary `FineRingE`-vector. -/
@[simp] theorem kappaVec_dotProduct (u : ι → ZMod 2) (z : ι → FineRingE) :
    kappaVec u ⬝ᵥ z = (u ⬝ᵥ piVec z) • kappa := by
  simp [dotProduct_eq_kappa_add_zeta]

/-- Dot product of a `zeta`-lifted binary vector with an arbitrary `FineRingE`-vector. -/
@[simp] theorem zetaVec_dotProduct (u : ι → ZMod 2) (z : ι → FineRingE) :
    zetaVec u ⬝ᵥ z = (u ⬝ᵥ piVec z) • zeta := by
  simp [dotProduct_eq_kappa_add_zeta]

/-- Dot product of two `kappa`-lifted binary vectors. -/
theorem kappaVec_dotProduct_kappaVec (u v : ι → ZMod 2) :
    kappaVec u ⬝ᵥ kappaVec v = (u ⬝ᵥ v) • kappa := by
  simp

/-- Dot product of a `zeta`-lifted binary vector with a `kappa`-lifted binary vector. -/
theorem zetaVec_dotProduct_kappaVec (u v : ι → ZMod 2) :
    zetaVec u ⬝ᵥ kappaVec v = (u ⬝ᵥ v) • zeta := by
  simp

/-- Every vector is left-orthogonal to every `zeta`-lifted binary vector. -/
@[simp] theorem dotProduct_zetaVec (w : ι → FineRingE) (v : ι → ZMod 2) :
    w ⬝ᵥ zetaVec v = 0 := by
  simp [dotProduct_eq_kappa_add_zeta]

end DotProduct

/-! ### Matrix lifts and projections -/

section Matrices

variable {ρ ι σ : Type*}

/-- Definitional unfolding of `FineRingE.kappaMatrix`. -/
theorem kappaMatrix_def :
    (kappaMatrix : Matrix ρ ι (ZMod 2) → Matrix ρ ι FineRingE) = fun G ↦ G.map (· • kappa) :=
  rfl

/-- Definitional unfolding of `FineRingE.piMatrix`. -/
theorem piMatrix_def :
    (piMatrix : Matrix ρ ι FineRingE → Matrix ρ ι (ZMod 2)) = fun G ↦ G.map pi := rfl

@[simp] theorem kappaMatrix_apply (G : Matrix ρ ι (ZMod 2)) (r : ρ) (c : ι) :
    kappaMatrix G r c = G r c • kappa := rfl

@[simp] theorem piMatrix_apply (G : Matrix ρ ι FineRingE) (r : ρ) (c : ι) :
    piMatrix G r c = (G r c).res := rfl

@[simp] theorem kappaMatrix_row (G : Matrix ρ ι (ZMod 2)) (r : ρ) :
    kappaMatrix G r = kappaVec (G r) := rfl

@[simp] theorem piMatrix_row (G : Matrix ρ ι FineRingE) (r : ρ) :
    piMatrix G r = piVec (G r) := rfl

@[simp] theorem piMatrix_kappaMatrix (G : Matrix ρ ι (ZMod 2)) :
    piMatrix (kappaMatrix G) = G := by
  ext r c; simp

/-- `kappaMatrix` is injective. -/
theorem kappaMatrix_injective :
    Function.Injective (kappaMatrix : Matrix ρ ι (ZMod 2) → Matrix ρ ι FineRingE) := by
  intro A B h
  simpa using congrArg piMatrix h

@[simp] theorem kappaMatrix_zero : kappaMatrix (0 : Matrix ρ ι (ZMod 2)) = 0 := by
  ext r c <;> simp

@[simp] theorem kappaMatrix_add (A B : Matrix ρ ι (ZMod 2)) :
    kappaMatrix (A + B) = kappaMatrix A + kappaMatrix B := by
  ext r c <;> simp

@[simp] theorem kappaMatrix_smul (c : ZMod 2) (A : Matrix ρ ι (ZMod 2)) :
    kappaMatrix (c • A) = c • kappaMatrix A := by
  ext r i <;> simp

/-- `kappaMatrix` commutes with subtraction. -/
theorem kappaMatrix_sub (A B : Matrix ρ ι (ZMod 2)) :
    kappaMatrix (A - B) = kappaMatrix A - kappaMatrix B := by
  ext r c <;> simp [sub_eq_add_neg]

@[simp] theorem kappaMatrix_transpose (A : Matrix ρ ι (ZMod 2)) :
    (kappaMatrix A)ᵀ = kappaMatrix Aᵀ := rfl

@[simp] theorem piMatrix_zero : piMatrix (0 : Matrix ρ ι FineRingE) = 0 := rfl

@[simp] theorem piMatrix_add (A B : Matrix ρ ι FineRingE) :
    piMatrix (A + B) = piMatrix A + piMatrix B := rfl

@[simp] theorem piMatrix_smul (c : ZMod 2) (A : Matrix ρ ι FineRingE) :
    piMatrix (c • A) = c • piMatrix A := rfl

/-- `piMatrix` commutes with subtraction. -/
theorem piMatrix_sub (A B : Matrix ρ ι FineRingE) :
    piMatrix (A - B) = piMatrix A - piMatrix B := rfl

@[simp] theorem piMatrix_transpose (A : Matrix ρ ι FineRingE) :
    (piMatrix A)ᵀ = piMatrix Aᵀ := rfl

/-- `kappaMatrix` preserves matrix multiplication. -/
theorem kappaMatrix_mul [Fintype ι] (A : Matrix ρ ι (ZMod 2)) (B : Matrix ι σ (ZMod 2)) :
    kappaMatrix (A * B) = kappaMatrix A * kappaMatrix B := by
  apply Matrix.ext
  intro r s
  exact (kappaVec_dotProduct_kappaVec (A r) (Bᵀ s)).symm

/-- `piMatrix` preserves matrix multiplication. -/
theorem piMatrix_mul [Fintype ι] (A : Matrix ρ ι FineRingE) (B : Matrix ι σ FineRingE) :
    piMatrix (A * B) = piMatrix A * piMatrix B := by
  apply Matrix.ext
  intro r s
  exact dotProduct_res (A r) (Bᵀ s)

end Matrices

end InformationTheory.Coding.FineRingE
