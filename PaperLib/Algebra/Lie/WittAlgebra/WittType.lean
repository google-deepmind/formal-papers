module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Witt-Type Lie Algebras and Yu's Lie Bracket Criterion

This module formalizes Yu's class of Witt-type Lie algebras $V(f)$ over a commutative ring $F$
associated to an abelian group $(A, +)$ and a map $f : A \to F$:

$$[e_a, e_b] = (f(b) - f(a)) e_{a+b}.$$

We establish Yu's necessary and sufficient condition for this bilinear bracket on the monoid
algebra $F[A]$ to satisfy the Jacobi identity
(`LieAlgebra.WittType.isLieBracket_wittTypeBracket_iff`), construct the canonical Lie algebra
carrier `LieAlgebra.WittType f` when $f : A \to+ F$ is additive, and equip
`LieAlgebra.WittType f` with its canonical basis $\{e_a\}_{a \in A}$ and commutative associative
group algebra product `LieAlgebra.WittType.groupMul`.

## Main declarations

* `LieAlgebra.WittType.wittTypeBracket`, `LieAlgebra.WittType.wittTypeBracket_single_single`,
  `LieAlgebra.WittType.wittTypeBracket_skew`, `LieAlgebra.WittType.wittTypeBracket_self`,
  `LieAlgebra.WittType.wittTypeBracket_jacobi_single`,
  `LieAlgebra.WittType.wittTypeBracket_jacobi_single_eq_defect`,
  `LieAlgebra.WittType.wittTypeBracket_jacobi_of_cond`,
  `LieAlgebra.WittType.wittTypeBracket_jacobi_of_add`,
  `LieAlgebra.WittType.isLieBracket_wittTypeBracket_iff`:
  Witt-type bilinear bracket on `AddMonoidAlgebra F A` and Yu's Lie bracket criterion.
* `LieAlgebra.WittType`, `LieAlgebra.WittType.ofAlg`, `LieAlgebra.WittType.toFinsuppEquiv`,
  `LieAlgebra.WittType.e`, `LieAlgebra.WittType.basis`, `LieAlgebra.WittType.lie_e_e`,
  `LieAlgebra.WittType.e_ne_zero`, `LieAlgebra.WittType.e_injective`,
  `LieAlgebra.WittType.ext_coeff`, `LieAlgebra.WittType.ext_e`,
  `LieAlgebra.WittType.linearMap_ext_e`, `LieAlgebra.WittType.not_isLieAbelian`:
  canonical Witt-type Lie algebra carrier `WittType f`, Lie algebra instances, basis API, and
  non-abelianity.
* `LieAlgebra.WittType.groupMul`, `LieAlgebra.WittType.groupMul_e_e`,
  `LieAlgebra.WittType.groupMul_comm`, `LieAlgebra.WittType.groupMul_assoc`,
  `LieAlgebra.WittType.not_isLieAbelian_classicalWittRat`:
  group algebra multiplication on `WittType f` and non-abelianity of the classical rational Witt
  algebra.

## References

* Ivan Kaygorodov, Mykola Khrypchenko, *Transposed Poisson structures on generalized Witt
  algebras and Block Lie algebras*, arXiv:2302.00403 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

/-- The Witt-type Lie algebra `V(f)` over a commutative ring `F` associated to an abelian group
`A` and an additive map `f : A →+ F`, with basis `{e a | a : A}` and Lie bracket
`⁅e a, e b⁆ = (f b - f a) • e (a + b)`. -/
@[ext]
structure WittType {F A : Type*} [CommRing F] [AddCommGroup A] (f : A →+ F) where
  /-- Underlying element of `AddMonoidAlgebra F A`. -/
  toAlg : AddMonoidAlgebra F A

namespace WittType

/-! ### 1. Witt-Type Bracket and Yu's Lie Bracket Criterion -/

section WittTypeBracket

variable {F A : Type*} [CommRing F] [AddCommMonoid A]

/-- The Witt-type bilinear bracket on `AddMonoidAlgebra F A` determined by `f : A → F`, sending
`(single a 1, single b 1)` to `(f b - f a) • single (a + b) 1`. -/
@[expose] noncomputable def wittTypeBracket (f : A → F) :
    AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A :=
  (AddMonoidAlgebra.basis A F).constr F fun a ↦
    (AddMonoidAlgebra.basis A F).constr F fun b ↦
      (f b - f a) • AddMonoidAlgebra.single (a + b) 1

/-- Definitional unfolding of `LieAlgebra.WittType.wittTypeBracket`. -/
theorem wittTypeBracket_def (f : A → F) :
    wittTypeBracket f =
      (AddMonoidAlgebra.basis A F).constr F fun a ↦
        (AddMonoidAlgebra.basis A F).constr F fun b ↦
          (f b - f a) • AddMonoidAlgebra.single (a + b) 1 := rfl

/-- Evaluation of `LieAlgebra.WittType.wittTypeBracket` on basis elements `single a 1` and
`single b 1`. -/
@[simp, grind =]
theorem wittTypeBracket_single_single (f : A → F) (a b : A) :
    wittTypeBracket f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) =
      (f b - f a) • AddMonoidAlgebra.single (a + b) 1 := by
  rw [wittTypeBracket_def, ← AddMonoidAlgebra.basis_apply (R := A) F a,
    Module.Basis.constr_basis, ← AddMonoidAlgebra.basis_apply (R := A) F b,
    Module.Basis.constr_basis]

/-- `LieAlgebra.WittType.wittTypeBracket f` is skew-symmetric for any `f : A → F`. -/
theorem wittTypeBracket_skew (f : A → F) (x y : AddMonoidAlgebra F A) :
    wittTypeBracket f x y = -wittTypeBracket f y x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, neg_add]
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply, hy₁, hy₂, neg_add]
    | single b s =>
      have hr : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : F) := by
        simp [AddMonoidAlgebra.smul_single]
      have hs : AddMonoidAlgebra.single b s = s • AddMonoidAlgebra.single b (1 : F) := by
        simp [AddMonoidAlgebra.smul_single]
      rw [hr, hs]
      simp only [map_smul, LinearMap.smul_apply, wittTypeBracket_single_single]
      rw [add_comm b a, smul_smul, smul_smul, smul_smul, smul_smul, ← neg_smul]
      congr 1
      ring

/-- `LieAlgebra.WittType.wittTypeBracket f` is alternating for any `f : A → F`. -/
theorem wittTypeBracket_self (f : A → F) (x : AddMonoidAlgebra F A) :
    wittTypeBracket f x x = 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero]
    rw [wittTypeBracket_skew f x₂ x₁, neg_add_cancel]
  | single a r =>
    have hr : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : F) := by
      simp [AddMonoidAlgebra.smul_single]
    rw [hr]
    simp only [map_smul, LinearMap.smul_apply, wittTypeBracket_single_single,
      sub_self, zero_smul, smul_zero]

/-- Explicit cyclic Jacobi sum of `LieAlgebra.WittType.wittTypeBracket f` on basis elements
`single a 1`, `single b 1`, `single c 1`. -/
theorem wittTypeBracket_jacobi_single (f : A → F) (a b c : A) :
    wittTypeBracket f (AddMonoidAlgebra.single a 1)
        (wittTypeBracket f (AddMonoidAlgebra.single b 1) (AddMonoidAlgebra.single c 1)) +
      wittTypeBracket f (AddMonoidAlgebra.single b 1)
        (wittTypeBracket f (AddMonoidAlgebra.single c 1) (AddMonoidAlgebra.single a 1)) +
      wittTypeBracket f (AddMonoidAlgebra.single c 1)
        (wittTypeBracket f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1)) =
      ((f c - f b) * (f (b + c) - f a) +
        (f a - f c) * (f (c + a) - f b) +
        (f b - f a) * (f (a + b) - f c)) •
        AddMonoidAlgebra.single (a + b + c) 1 := by
  simp only [wittTypeBracket_single_single, map_smul, smul_smul]
  rw [show a + (b + c) = a + b + c by ac_rfl, show b + (c + a) = a + b + c by ac_rfl,
    show c + (a + b) = a + b + c by ac_rfl, ← add_smul, ← add_smul]

/-- Factored defect form of the cyclic Jacobi sum of `LieAlgebra.WittType.wittTypeBracket f` on
basis elements `single a 1`, `single b 1`, `single c 1`. -/
theorem wittTypeBracket_jacobi_single_eq_defect (f : A → F) (a b c : A) :
    wittTypeBracket f (AddMonoidAlgebra.single a 1)
        (wittTypeBracket f (AddMonoidAlgebra.single b 1) (AddMonoidAlgebra.single c 1)) +
      wittTypeBracket f (AddMonoidAlgebra.single b 1)
        (wittTypeBracket f (AddMonoidAlgebra.single c 1) (AddMonoidAlgebra.single a 1)) +
      wittTypeBracket f (AddMonoidAlgebra.single c 1)
        (wittTypeBracket f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1)) =
      -((f (b + c) - f b - f c) * (f b - f c) +
        (f (c + a) - f c - f a) * (f c - f a) +
        (f (a + b) - f a - f b) * (f a - f b)) •
        AddMonoidAlgebra.single (a + b + c) 1 := by
  rw [wittTypeBracket_jacobi_single]; congr 1; ring

private noncomputable def cyclicJacobiLinear (B : AddMonoidAlgebra F A →ₗ[F]
    AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A)
    (y z : AddMonoidAlgebra F A) : AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A where
  toFun x := B x (B y z) + B y (B z x) + B z (B x y)
  map_add' x₁ x₂ := by simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r x := by simp only [map_smul, LinearMap.smul_apply, smul_add, RingHom.id_apply]

/-- When `(f (a + b) - f a - f b) * (f a - f b) = 0` for all `a, b : A`,
`LieAlgebra.WittType.wittTypeBracket f` satisfies the cyclic Jacobi identity on
`AddMonoidAlgebra F A`. -/
theorem wittTypeBracket_jacobi_of_cond (f : A → F)
    (hf : ∀ a b : A, (f (a + b) - f a - f b) * (f a - f b) = 0)
    (x y z : AddMonoidAlgebra F A) :
    wittTypeBracket f x (wittTypeBracket f y z) +
      wittTypeBracket f y (wittTypeBracket f z x) +
      wittTypeBracket f z (wittTypeBracket f x y) = 0 := by
  let bas := AddMonoidAlgebra.basis A F
  have hrot : ∀ p q r : AddMonoidAlgebra F A,
      cyclicJacobiLinear (wittTypeBracket f) q r p =
        cyclicJacobiLinear (wittTypeBracket f) p q r := fun p q r ↦ by
    simp only [cyclicJacobiLinear, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  have h1 : ∀ b c : A,
      cyclicJacobiLinear (wittTypeBracket f) (bas b) (bas c) = 0 := fun b c ↦
    bas.ext fun a ↦ by
      simp only [cyclicJacobiLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, bas,
        AddMonoidAlgebra.basis_apply, wittTypeBracket_jacobi_single_eq_defect,
        hf b c, hf c a, hf a b, add_zero, neg_zero, zero_smul]
  have h2 : ∀ c : A, ∀ p : AddMonoidAlgebra F A,
      cyclicJacobiLinear (wittTypeBracket f) (bas c) p = 0 := fun c p ↦
    bas.ext fun b ↦ by
      rw [LinearMap.zero_apply, hrot]
      exact DFunLike.congr_fun (h1 b c) p
  have h3 : ∀ p q : AddMonoidAlgebra F A,
      cyclicJacobiLinear (wittTypeBracket f) q p = 0 := fun p q ↦
    bas.ext fun c ↦ by
      rw [LinearMap.zero_apply, hrot]
      exact DFunLike.congr_fun (h2 c q) p
  exact DFunLike.congr_fun (h3 z y) x

/-- For any additive map `f : A →+ F`, `LieAlgebra.WittType.wittTypeBracket f` satisfies the
cyclic Jacobi identity on `AddMonoidAlgebra F A`. -/
theorem wittTypeBracket_jacobi_of_add (f : A →+ F) (x y z : AddMonoidAlgebra F A) :
    wittTypeBracket f x (wittTypeBracket f y z) +
      wittTypeBracket f y (wittTypeBracket f z x) +
      wittTypeBracket f z (wittTypeBracket f x y) = 0 :=
  wittTypeBracket_jacobi_of_cond f (fun a b ↦ by simp) x y z

/-- Yu's Jacobi necessity: if `f 0 = 0` and `LieAlgebra.WittType.wittTypeBracket f` satisfies the
cyclic Jacobi identity on `AddMonoidAlgebra F A`, then
`(f (a + b) - f a - f b) * (f a - f b) = 0` for all `a, b : A`. -/
theorem eq_zero_mul_of_isLieBracket_wittTypeBracket (f : A → F) (hf0 : f 0 = 0)
    (hJ : ∀ x y z : AddMonoidAlgebra F A,
      wittTypeBracket f x (wittTypeBracket f y z) +
        wittTypeBracket f y (wittTypeBracket f z x) +
        wittTypeBracket f z (wittTypeBracket f x y) = 0)
    (a b : A) :
    (f (a + b) - f a - f b) * (f a - f b) = 0 := by
  classical
  have hj := congrArg (fun u : AddMonoidAlgebra F A ↦ u.coeff (a + b))
    (hJ (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1)
      (AddMonoidAlgebra.single 0 1))
  rw [wittTypeBracket_jacobi_single] at hj
  simp only [add_zero, zero_add, hf0, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hj
  have hneg : -((f (a + b) - f a - f b) * (f a - f b)) = 0 := by
    calc -((f (a + b) - f a - f b) * (f a - f b))
        = (0 - f b) * (f b - f a) + (f a - 0) * (f a - f b) +
            (f b - f a) * (f (a + b) - 0) := by ring
      _ = 0 := hj
  exact neg_eq_zero.mp hneg

/-- Yu's Lie bracket criterion: when `f 0 = 0`, `LieAlgebra.WittType.wittTypeBracket f` defines a
Lie bracket on `AddMonoidAlgebra F A` if and only if
`(f (a + b) - f a - f b) * (f a - f b) = 0` for all `a, b : A`. -/
theorem isLieBracket_wittTypeBracket_iff (f : A → F) (hf0 : f 0 = 0) :
    ((∀ x : AddMonoidAlgebra F A, wittTypeBracket f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        wittTypeBracket f x (wittTypeBracket f y z) +
          wittTypeBracket f y (wittTypeBracket f z x) +
          wittTypeBracket f z (wittTypeBracket f x y) = 0)) ↔
      ∀ a b : A, (f (a + b) - f a - f b) * (f a - f b) = 0 :=
  ⟨fun ⟨_, hJ⟩ ↦ eq_zero_mul_of_isLieBracket_wittTypeBracket f hf0 hJ,
    fun h ↦ ⟨wittTypeBracket_self f, wittTypeBracket_jacobi_of_cond f h⟩⟩

end WittTypeBracket

/-! ### 2. Canonical Witt-Type Lie Algebra Carrier `V(f)` -/

section Carrier

variable {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F}

/-- Construct an element of `WittType f` from an element of `AddMonoidAlgebra F A`. -/
@[expose] def ofAlg (x : AddMonoidAlgebra F A) : WittType f := ⟨x⟩

@[simp, grind =] theorem toAlg_ofAlg (x : AddMonoidAlgebra F A) : (ofAlg (f := f) x).toAlg = x :=
  rfl

@[simp, grind =] theorem ofAlg_toAlg (x : WittType f) : ofAlg x.toAlg = x := rfl

/-- Injectivity of `LieAlgebra.WittType.toAlg`. -/
theorem toAlg_injective : Function.Injective (toAlg : WittType f → AddMonoidAlgebra F A) :=
  fun _ _ h ↦ WittType.ext h

/-- Zero element of `WittType f`. -/
noncomputable instance instZero : Zero (WittType f) := ⟨⟨0⟩⟩

/-- Addition on `WittType f`. -/
noncomputable instance instAdd : Add (WittType f) := ⟨fun x y ↦ ⟨x.toAlg + y.toAlg⟩⟩

/-- Negation on `WittType f`. -/
noncomputable instance instNeg : Neg (WittType f) := ⟨fun x ↦ ⟨-x.toAlg⟩⟩

/-- Subtraction on `WittType f`. -/
noncomputable instance instSub : Sub (WittType f) := ⟨fun x y ↦ ⟨x.toAlg - y.toAlg⟩⟩

/-- Natural number scalar multiplication on `WittType f`. -/
noncomputable instance instSMulNat : SMul ℕ (WittType f) := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩

/-- Integer scalar multiplication on `WittType f`. -/
noncomputable instance instSMulInt : SMul ℤ (WittType f) := ⟨fun z x ↦ ⟨z • x.toAlg⟩⟩

/-- `F`-scalar multiplication on `WittType f`. -/
noncomputable instance instSMul : SMul F (WittType f) := ⟨fun c x ↦ ⟨c • x.toAlg⟩⟩

/-- Lie bracket on `WittType f` induced by `LieAlgebra.WittType.wittTypeBracket`. -/
noncomputable instance instBracket : Bracket (WittType f) (WittType f) :=
  ⟨fun x y ↦ ⟨wittTypeBracket f x.toAlg y.toAlg⟩⟩

@[simp, grind =] theorem toAlg_zero : (0 : WittType f).toAlg = 0 := rfl

@[simp, grind =] theorem toAlg_add (x y : WittType f) : (x + y).toAlg = x.toAlg + y.toAlg := rfl

@[simp, grind =] theorem toAlg_neg (x : WittType f) : (-x).toAlg = -x.toAlg := rfl

@[simp, grind =] theorem toAlg_sub (x y : WittType f) : (x - y).toAlg = x.toAlg - y.toAlg := rfl

@[simp, grind =] theorem toAlg_smul (c : F) (x : WittType f) : (c • x).toAlg = c • x.toAlg := rfl

@[simp, grind =] theorem toAlg_lie (x y : WittType f) :
    ⁅x, y⁆.toAlg = wittTypeBracket f x.toAlg y.toAlg := rfl

/-- `AddCommGroup` instance on `WittType f`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WittType f) :=
  toAlg_injective.addCommGroup toAlg rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module F` instance on `WittType f`. -/
noncomputable instance instModule : Module F (WittType f) :=
  toAlg_injective.module F { toFun := toAlg, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- `LieRing` instance on `WittType f`. -/
noncomputable instance instLieRing : LieRing (WittType f) where
  add_lie x y z := toAlg_injective (by simp)
  lie_add x y z := toAlg_injective (by simp)
  lie_self x := toAlg_injective (by simpa using wittTypeBracket_self f x.toAlg)
  leibniz_lie x y z := toAlg_injective <| by
    have hj := wittTypeBracket_jacobi_of_add f x.toAlg y.toAlg z.toAlg
    have hs1 : wittTypeBracket f y.toAlg (wittTypeBracket f z.toAlg x.toAlg) =
        -wittTypeBracket f y.toAlg (wittTypeBracket f x.toAlg z.toAlg) := by
      rw [wittTypeBracket_skew f z.toAlg x.toAlg, map_neg]
    have hs2 : wittTypeBracket f z.toAlg (wittTypeBracket f x.toAlg y.toAlg) =
        -wittTypeBracket f (wittTypeBracket f x.toAlg y.toAlg) z.toAlg :=
      wittTypeBracket_skew f z.toAlg (wittTypeBracket f x.toAlg y.toAlg)
    rw [hs1, hs2] at hj
    simp only [toAlg_lie, toAlg_add]
    apply eq_of_sub_eq_zero
    rw [← hj]
    abel

/-- `LieAlgebra F` instance on `WittType f`. -/
noncomputable instance instLieAlgebra : LieAlgebra F (WittType f) where
  lie_smul c x y := toAlg_injective (by simp)

/-- `F`-linear equivalence identifying `WittType f` with `A →₀ F`. -/
@[expose] noncomputable def toFinsuppEquiv : WittType f ≃ₗ[F] (A →₀ F) where
  toFun x := x.toAlg.coeff
  invFun c := ⟨AddMonoidAlgebra.ofCoeff c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical basis element `e a` of `WittType f` indexed by `a : A`. -/
@[expose] noncomputable def e (a : A) : WittType f := ⟨AddMonoidAlgebra.single a 1⟩

/-- Definitional unfolding of `LieAlgebra.WittType.e`. -/
theorem e_def (a : A) : (e a : WittType f) = ⟨AddMonoidAlgebra.single a 1⟩ := rfl

@[simp, grind =]
theorem toAlg_e (a : A) : (e a : WittType f).toAlg = AddMonoidAlgebra.single a 1 := rfl

@[simp, grind =]
theorem toFinsuppEquiv_e (a : A) :
    toFinsuppEquiv (e a : WittType f) = Finsupp.single a 1 := by
  ext c
  change (e a : WittType f).toAlg.coeff c = (Finsupp.single a 1) c
  simp

@[simp, grind =]
theorem toFinsuppEquiv_symm_single (a : A) (r : F) :
    (toFinsuppEquiv : WittType f ≃ₗ[F] (A →₀ F)).symm (Finsupp.single a r) = r • e a := by
  apply toAlg_injective
  simp [toFinsuppEquiv, AddMonoidAlgebra.smul_single]

/-- The canonical `F`-basis `{e a | a : A}` of `WittType f`. -/
@[expose] noncomputable def basis : Module.Basis A F (WittType f) :=
  Module.Basis.ofRepr toFinsuppEquiv

@[simp, grind =]
theorem basis_apply (a : A) :
    (basis : Module.Basis A F (WittType f)) a = e a := by
  rw [basis, Module.Basis.coe_ofRepr]
  simp

/-- The defining Lie bracket relation on basis elements of `WittType f`:
`⁅e a, e b⁆ = (f b - f a) • e (a + b)`. -/
@[simp, grind =]
theorem lie_e_e (a b : A) :
    ⁅(e a : WittType f), (e b : WittType f)⁆ = (f b - f a) • e (a + b) := by
  apply toAlg_injective
  simp [wittTypeBracket_single_single, AddMonoidAlgebra.smul_single]

/-- Over any nontrivial commutative ring `F`, each basis vector `e a` is nonzero. -/
theorem e_ne_zero [Nontrivial F] (a : A) : (e a : WittType f) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : WittType f ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_e, Finsupp.single_eq_same, map_zero, FunLike.coe_zero,
    Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `F`, the map `a ↦ e a` is injective. -/
theorem e_injective [Nontrivial F] : Function.Injective (e : A → WittType f) := by
  intro a b h
  have h1 := congrArg (fun x : WittType f ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_e, Finsupp.single_eq_same] at h1
  by_contra hne
  simp [Ne.symm hne] at h1

/-- Two elements of `WittType f` are equal iff all their `toFinsuppEquiv` coordinates agree. -/
theorem ext_coeff {x y : WittType f}
    (h : ∀ a : A, toFinsuppEquiv x a = toFinsuppEquiv y a) : x = y :=
  toFinsuppEquiv.injective (Finsupp.ext h)

/-- Two Lie algebra homomorphisms out of `WittType f` agree iff they agree on all generators
`e a`. -/
theorem ext_e {L' : Type*} [LieRing L'] [LieAlgebra F L'] {φ₁ φ₂ : WittType f →ₗ⁅F⁆ L'}
    (h : ∀ a : A, φ₁ (e a) = φ₂ (e a)) : φ₁ = φ₂ := by
  refine LieHom.ext fun x ↦ ?_
  have hlin : (φ₁ : WittType f →ₗ[F] L') = (φ₂ : WittType f →ₗ[F] L') :=
    (basis : Module.Basis A F (WittType f)).ext fun a ↦ by simpa using h a
  exact DFunLike.congr_fun hlin x

/-- Two `F`-linear maps out of `WittType f` agree iff they agree on all basis elements `e a`. -/
theorem linearMap_ext_e {M : Type*} [AddCommMonoid M] [Module F M]
    {φ₁ φ₂ : WittType f →ₗ[F] M} (h : ∀ a : A, φ₁ (e a) = φ₂ (e a)) : φ₁ = φ₂ :=
  (basis : Module.Basis A F (WittType f)).ext fun a ↦ by simpa using h a

/-- Whenever `f ≠ 0`, `WittType f` is not Lie abelian. -/
theorem not_isLieAbelian_of_ne_zero (hf : f ≠ 0) : ¬IsLieAbelian (WittType f) := by
  classical
  intro hab
  obtain ⟨a, hfa⟩ : ∃ a : A, f a ≠ 0 := by
    by_contra! hzero
    exact hf (DFunLike.ext _ _ hzero)
  have hlie : ⁅(e a : WittType f), (e (0 : A) : WittType f)⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  have hc := congrArg (fun x : WittType f ↦ toFinsuppEquiv x a) hlie
  simp only [lie_e_e, add_zero, map_zero, zero_sub, map_smul, toFinsuppEquiv_e,
    FunLike.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    FunLike.coe_zero, Pi.zero_apply, neg_eq_zero] at hc
  exact hfa hc

/-- Whenever `A` is nontrivial and `f : A →+ F` is injective, `WittType f` is not Lie abelian. -/
theorem not_isLieAbelian [Nontrivial A] (hf : Function.Injective f) :
    ¬IsLieAbelian (WittType f) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact not_isLieAbelian_of_ne_zero fun h0 ↦
    ha (hf (by rw [h0, AddMonoidHom.zero_apply, map_zero]))

end Carrier

/-! ### 3. Group Algebra Multiplication on `WittType f` -/

section GroupMul

variable {F A : Type*} [CommRing F] [AddCommGroup A] {f : A →+ F}

/-- The group algebra multiplication on `WittType f`, induced by `AddMonoidAlgebra`
multiplication and sending `(e a, e b)` to `e (a + b)`. -/
@[expose] noncomputable def groupMul : WittType f →ₗ[F] WittType f →ₗ[F] WittType f :=
  LinearMap.mk₂ F (fun x y ↦ ⟨x.toAlg * y.toAlg⟩)
    (fun _ _ _ ↦ toAlg_injective (by simp [add_mul]))
    (fun _ _ _ ↦ toAlg_injective (by simp))
    (fun _ _ _ ↦ toAlg_injective (by simp [mul_add]))
    (fun _ _ _ ↦ toAlg_injective (by simp))

/-- Definitional unfolding of `LieAlgebra.WittType.groupMul`. -/
theorem groupMul_def :
    (groupMul : WittType f →ₗ[F] WittType f →ₗ[F] WittType f) =
      LinearMap.mk₂ F (fun x y ↦ ⟨x.toAlg * y.toAlg⟩)
        (fun _ _ _ ↦ toAlg_injective (by simp [add_mul]))
        (fun _ _ _ ↦ toAlg_injective (by simp))
        (fun _ _ _ ↦ toAlg_injective (by simp [mul_add]))
        (fun _ _ _ ↦ toAlg_injective (by simp)) := rfl

@[simp, grind =] theorem toAlg_groupMul (x y : WittType f) :
    (groupMul x y).toAlg = x.toAlg * y.toAlg := rfl

/-- Evaluation of `LieAlgebra.WittType.groupMul` on basis vectors `e a` and `e b`. -/
@[simp, grind =] theorem groupMul_e_e (a b : A) :
    groupMul (e a : WittType f) (e b) = e (a + b) :=
  toAlg_injective (by simp [AddMonoidAlgebra.single_mul_single])

/-- Left identity property `groupMul (e 0) x = x`. -/
@[simp, grind =] theorem groupMul_e_zero_left (x : WittType f) : groupMul (e (0 : A)) x = x :=
  toAlg_injective <| by rw [toAlg_groupMul, toAlg_e, ← AddMonoidAlgebra.one_def, one_mul]

/-- Right identity property `groupMul x (e 0) = x`. -/
@[simp, grind =] theorem groupMul_e_zero_right (x : WittType f) : groupMul x (e (0 : A)) = x :=
  toAlg_injective <| by rw [toAlg_groupMul, toAlg_e, ← AddMonoidAlgebra.one_def, mul_one]

/-- `LieAlgebra.WittType.groupMul` is commutative. -/
theorem groupMul_comm (x y : WittType f) : groupMul x y = groupMul y x :=
  toAlg_injective (by rw [toAlg_groupMul, toAlg_groupMul, mul_comm])

/-- `LieAlgebra.WittType.groupMul` is associative. -/
theorem groupMul_assoc (x y z : WittType f) :
    groupMul (groupMul x y) z = groupMul x (groupMul y z) :=
  toAlg_injective (by simp [mul_assoc])

/-- The classical Witt algebra `WittType (Int.castAddHom ℚ)` over `ℚ` indexed by `ℤ` is not
Lie abelian. -/
theorem not_isLieAbelian_classicalWittRat : ¬IsLieAbelian (WittType (Int.castAddHom ℚ)) :=
  not_isLieAbelian Int.cast_injective

end GroupMul

end WittType

end LieAlgebra
