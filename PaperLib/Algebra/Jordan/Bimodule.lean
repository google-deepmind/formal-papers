module

public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Jordan Actions, Jordan Bimodules, and Subalgebra Inheritance

Foundational representation theory of commutative Jordan algebras over arbitrary commutative
rings `R`:

1. **Left and right Jordan actions**: `CommJordan.IsRightAction`
   ($(x \triangleleft a^2) \triangleleft a = (x \triangleleft a) \triangleleft a^2$) and
   `CommJordan.IsLeftAction` ($a \triangleright (a^2 \triangleright x) =
   a^2 \triangleright (a \triangleright x)$) for `R`-bilinear maps, flip equivalence between left
   and right actions, and canonical left actions `CommJordan.regLeftAction` on $A$ and
   `CommJordan.dualLeftAction` on $A^* = \mathrm{Hom}_R(A, R)$.
2. **Jordan bimodules**: `CommJordan.IsBimodule` encoding symmetry ($x a = a x$), Jordan action
   compatibility ($a(a^2 x) = a^2(x a)$), and the bimodule identity
   $(a^2 b)x - a^2(b x) = 2[(a b)(a x) - a(b(a x))]$, together with the regular Jordan bimodule
   `CommJordan.isBimodule_reg` when `2` is invertible in `R`.
3. **Subalgebra inheritance and abelian Jordan synonym**:
   `NonUnitalSubalgebra.toNonUnitalNonAssocCommRing`, `NonUnitalSubalgebra.instIsCommJordan`,
   and the zero-multiplication type wrapper `CommJordan.Abelian`.
4. **Nontrivial positive and negative witnesses**: regular and dual left actions and regular
   bimodules on the nonassociative simple spin factor `SpinFactor (dotBilin ℚ)`, contrasted with
   bilinear maps failing `IsLeftAction` / `IsRightAction` and a left Jordan action failing the
   third Jordan bimodule axiom.

## Main declarations

- `CommJordan.IsRightAction`, `CommJordan.isRightAction_def`, `CommJordan.isRightAction_iff`,
  `CommJordan.IsRightAction.apply`, `CommJordan.isRightAction_zero`
- `CommJordan.IsLeftAction`, `CommJordan.isLeftAction_def`, `CommJordan.isLeftAction_iff`,
  `CommJordan.IsLeftAction.apply`, `CommJordan.isLeftAction_zero`,
  `CommJordan.isRightAction_iff_isLeftAction_flip`,
  `CommJordan.isLeftAction_iff_isRightAction_flip`
- `CommJordan.regLeftAction`, `CommJordan.isLeftAction_regLeftAction`,
  `CommJordan.dualLeftAction`, `CommJordan.isLeftAction_dualLeftAction`
- `CommJordan.IsBimodule`, `CommJordan.isBimodule_def`, `CommJordan.isBimodule_iff`,
  `CommJordan.IsBimodule.symm_action`, `CommJordan.IsBimodule.isLeftAction`,
  `CommJordan.IsBimodule.isRightAction`, `CommJordan.IsBimodule.bim3`,
  `CommJordan.isBimodule_zero`, `CommJordan.isBimodule_reg`
- `CommJordan.Abelian`, `CommJordan.Abelian.toLinearEquiv`,
  `NonUnitalSubalgebra.toNonUnitalNonAssocCommRing`, `NonUnitalSubalgebra.instIsCommJordan`
- `CommJordan.exists_nonzero_isLeftAction_dual_spinFactor_rat`,
  `CommJordan.exists_not_isLeftAction_spinFactor_rat`,
  `CommJordan.exists_isLeftAction_not_isBimodule_rat`

## References

* A. L. Agore, G. Militaru, *The factorization problem for Jordan algebras. Applications*,
  arXiv:2202.05121 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NonUnitalSubalgebra

section CommJordanInheritance

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]

/-- A non-unital `R`-subalgebra of a commutative nonassociative ring inherits
`NonUnitalNonAssocCommRing`. -/
instance (priority := 100) toNonUnitalNonAssocCommRing (S : NonUnitalSubalgebra R A) :
    NonUnitalNonAssocCommRing S where
  __ := S.toNonUnitalNonAssocRing
  mul_comm a b := Subtype.ext (mul_comm (a : A) (b : A))

/-- A non-unital `R`-subalgebra of a commutative Jordan algebra inherits `IsCommJordan`. -/
instance instIsCommJordan [IsCommJordan A] (S : NonUnitalSubalgebra R A) : IsCommJordan S where
  lmul_comm_rmul_rmul a b := Subtype.ext (IsCommJordan.lmul_comm_rmul_rmul (a : A) (b : A))

end CommJordanInheritance

end NonUnitalSubalgebra

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

/-! ### 1. Left and Right Actions of a Jordan Algebra -/

section Actions

variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup M] [Module R M]

/-- A *right action* of a commutative Jordan `R`-algebra `A` on an `R`-module `M` is an
`R`-bilinear map `actR : M →ₗ[R] A →ₗ[R] M` satisfying
`(x ◁ a^2) ◁ a = (x ◁ a) ◁ a^2` for all `x ∈ M` and `a ∈ A`. -/
def IsRightAction (actR : M →ₗ[R] A →ₗ[R] M) : Prop :=
  ∀ (x : M) (a : A), actR (actR x (a * a)) a = actR (actR x a) (a * a)

/-- Definitional unfolding of `CommJordan.IsRightAction`. -/
theorem isRightAction_def (actR : M →ₗ[R] A →ₗ[R] M) :
    IsRightAction actR =
      (∀ (x : M) (a : A), actR (actR x (a * a)) a = actR (actR x a) (a * a)) :=
  rfl

/-- Characterization of `CommJordan.IsRightAction`. -/
@[simp, grind =]
theorem isRightAction_iff {actR : M →ₗ[R] A →ₗ[R] M} :
    IsRightAction actR ↔
      ∀ (x : M) (a : A), actR (actR x (a * a)) a = actR (actR x a) (a * a) :=
  Iff.rfl

/-- Action equation `(x ◁ a^2) ◁ a = (x ◁ a) ◁ a^2` for a right Jordan action. -/
theorem IsRightAction.apply {actR : M →ₗ[R] A →ₗ[R] M} (h : IsRightAction actR)
    (x : M) (a : A) : actR (actR x (a * a)) a = actR (actR x a) (a * a) :=
  h x a

/-- The zero bilinear map is a right action of `A` on `M`. -/
theorem isRightAction_zero : IsRightAction (0 : M →ₗ[R] A →ₗ[R] M) :=
  fun _ _ ↦ by simp

/-- A *left action* of a commutative Jordan `R`-algebra `A` on an `R`-module `M` is an
`R`-bilinear map `actL : A →ₗ[R] M →ₗ[R] M` satisfying
`a ▷ (a^2 ▷ x) = a^2 ▷ (a ▷ x)` for all `a ∈ A` and `x ∈ M`. -/
def IsLeftAction (actL : A →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ (a : A) (x : M), actL a (actL (a * a) x) = actL (a * a) (actL a x)

/-- Definitional unfolding of `CommJordan.IsLeftAction`. -/
theorem isLeftAction_def (actL : A →ₗ[R] M →ₗ[R] M) :
    IsLeftAction actL =
      (∀ (a : A) (x : M), actL a (actL (a * a) x) = actL (a * a) (actL a x)) :=
  rfl

/-- Characterization of `CommJordan.IsLeftAction`. -/
@[simp, grind =]
theorem isLeftAction_iff {actL : A →ₗ[R] M →ₗ[R] M} :
    IsLeftAction actL ↔
      ∀ (a : A) (x : M), actL a (actL (a * a) x) = actL (a * a) (actL a x) :=
  Iff.rfl

/-- Action equation `a ▷ (a^2 ▷ x) = a^2 ▷ (a ▷ x)` for a left Jordan action. -/
theorem IsLeftAction.apply {actL : A →ₗ[R] M →ₗ[R] M} (h : IsLeftAction actL)
    (a : A) (x : M) : actL a (actL (a * a) x) = actL (a * a) (actL a x) :=
  h a x

/-- The zero bilinear map is a left action of `A` on `M`. -/
theorem isLeftAction_zero : IsLeftAction (0 : A →ₗ[R] M →ₗ[R] M) :=
  fun _ _ ↦ by simp

/-- Flipping arguments relates right Jordan actions `M →ₗ[R] A →ₗ[R] M` to left Jordan
actions `A →ₗ[R] M →ₗ[R] M`. -/
theorem isRightAction_iff_isLeftAction_flip (actR : M →ₗ[R] A →ₗ[R] M) :
    IsRightAction actR ↔ IsLeftAction actR.flip :=
  ⟨fun h a x ↦ by simpa only [LinearMap.flip_apply] using h x a,
   fun h x a ↦ by simpa only [LinearMap.flip_apply] using h a x⟩

/-- Flipping arguments relates left Jordan actions `A →ₗ[R] M →ₗ[R] M` to right Jordan
actions `M →ₗ[R] A →ₗ[R] M`. -/
theorem isLeftAction_iff_isRightAction_flip (actL : A →ₗ[R] M →ₗ[R] M) :
    IsLeftAction actL ↔ IsRightAction actL.flip :=
  ⟨fun h x a ↦ by simpa only [LinearMap.flip_apply] using h a x,
   fun h a x ↦ by simpa only [LinearMap.flip_apply] using h x a⟩

end Actions

/-! ### 2. Canonical Regular and Dual Left Actions -/

section CanonicalLeftActions

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The canonical left multiplication action `a ▷ b = a * b` of `A` on itself. -/
def regLeftAction : A →ₗ[R] A →ₗ[R] A := LinearMap.mul R A

/-- Definitional formula for `CommJordan.regLeftAction`. -/
theorem regLeftAction_def : regLeftAction R A = LinearMap.mul R A := rfl

/-- Evaluation of `CommJordan.regLeftAction`. -/
@[simp, grind =]
theorem regLeftAction_apply (a b : A) : regLeftAction R A a b = a * b := rfl

/-- The regular multiplication map `a ▷ b = a * b` is a left action of any commutative Jordan
algebra `A` on itself. -/
theorem isLeftAction_regLeftAction [IsCommJordan A] : IsLeftAction (regLeftAction R A) := by
  intro a b
  simp only [regLeftAction_apply]
  rw [mul_comm (a * a) b, ← IsCommJordan.lmul_comm_rmul_rmul a b, mul_comm (a * b) (a * a)]

/-- The canonical dual left action `(a ▷ a*)(b) = a*(a * b)` of `A` on `Module.Dual R A`. -/
def dualLeftAction : A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  Module.Dual.transpose ∘ₗ LinearMap.mul R A

/-- Definitional formula for `CommJordan.dualLeftAction`. -/
theorem dualLeftAction_def :
    dualLeftAction R A = Module.Dual.transpose ∘ₗ LinearMap.mul R A :=
  rfl

/-- Pointwise evaluation `(a ▷ φ) b = φ (a * b)` of `CommJordan.dualLeftAction`. -/
@[simp, grind =]
theorem dualLeftAction_apply (a : A) (φ : Module.Dual R A) (b : A) :
    dualLeftAction R A a φ b = φ (a * b) :=
  rfl

/-- The canonical dual map `(a ▷ a*)(b) = a*(a * b)` is a left action of any commutative Jordan
algebra `A` on `Module.Dual R A`. -/
theorem isLeftAction_dualLeftAction [IsCommJordan A] : IsLeftAction (dualLeftAction R A) := by
  intro a φ
  ext b
  simp only [dualLeftAction_apply]
  exact congrArg φ (isLeftAction_regLeftAction R A a b).symm

end CanonicalLeftActions

/-! ### 3. Jordan Bimodules -/

section Bimodule

variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup M] [Module R M]

/-- A *Jordan bimodule* over a commutative Jordan `R`-algebra `A` consists of `R`-bilinear maps
`l : A →ₗ[R] M →ₗ[R] M` and `r : M →ₗ[R] A →ₗ[R] M` satisfying:
1. symmetry `r x a = l a x`,
2. Jordan action law `l a (l (a * a) x) = l (a * a) (r x a)`,
3. bimodule associativity defect
   `l (a * a * b) x - l (a * a) (l b x) = 2 • (l (a * b) (l a x) - l a (l b (l a x)))`. -/
def IsBimodule (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M) : Prop :=
  (∀ (x : M) (a : A), r x a = l a x) ∧
  (∀ (a : A) (x : M), l a (l (a * a) x) = l (a * a) (r x a)) ∧
  (∀ (a b : A) (x : M),
    l (a * a * b) x - l (a * a) (l b x) =
      (2 : R) • (l (a * b) (l a x) - l a (l b (l a x))))

/-- Definitional unfolding of `CommJordan.IsBimodule`. -/
theorem isBimodule_def (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M) :
    IsBimodule l r =
      ((∀ (x : M) (a : A), r x a = l a x) ∧
       (∀ (a : A) (x : M), l a (l (a * a) x) = l (a * a) (r x a)) ∧
       (∀ (a b : A) (x : M),
         l (a * a * b) x - l (a * a) (l b x) =
           (2 : R) • (l (a * b) (l a x) - l a (l b (l a x))))) :=
  rfl

/-- Characterization of `CommJordan.IsBimodule`. -/
@[simp, grind =]
theorem isBimodule_iff {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M} :
    IsBimodule l r ↔
      (∀ (x : M) (a : A), r x a = l a x) ∧
      (∀ (a : A) (x : M), l a (l (a * a) x) = l (a * a) (r x a)) ∧
      (∀ (a b : A) (x : M),
        l (a * a * b) x - l (a * a) (l b x) =
          (2 : R) • (l (a * b) (l a x) - l a (l b (l a x)))) :=
  Iff.rfl

/-- Symmetry `x a = a x` of a Jordan bimodule. -/
theorem IsBimodule.symm_action {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M}
    (h : IsBimodule l r) (x : M) (a : A) : r x a = l a x :=
  h.1 x a

/-- The left map `l` of a Jordan bimodule is a left Jordan action. -/
theorem IsBimodule.isLeftAction {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M}
    (h : IsBimodule l r) : IsLeftAction l :=
  fun a x ↦ by rw [h.2.1 a x, h.1 x a]

/-- The right map `r` of a Jordan bimodule is a right Jordan action. -/
theorem IsBimodule.isRightAction {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M}
    (h : IsBimodule l r) : IsRightAction r :=
  fun x a ↦ by rw [h.1, h.1, h.1, h.1, (h.isLeftAction a x).symm]

/-- Third defining compatibility `(a^2 b)x - a^2(b x) = 2[(a b)(a x) - a(b(a x))]` of a Jordan
bimodule. -/
theorem IsBimodule.bim3 {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M}
    (h : IsBimodule l r) (a b : A) (x : M) :
    l (a * a * b) x - l (a * a) (l b x) =
      (2 : R) • (l (a * b) (l a x) - l a (l b (l a x))) :=
  h.2.2 a b x

/-- The zero pair `(0, 0)` forms a Jordan bimodule. -/
theorem isBimodule_zero :
    IsBimodule (0 : A →ₗ[R] M →ₗ[R] M) (0 : M →ₗ[R] A →ₗ[R] M) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

end Bimodule

section RegularBimodule

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [IsCommJordan A] [Invertible (2 : R)]

/-- Regular multiplication `(regLeftAction R A, (regLeftAction R A).flip)` makes any commutative
Jordan algebra with `Invertible (2 : R)` into a Jordan bimodule over itself. -/
theorem isBimodule_reg :
    IsBimodule (regLeftAction R A) (regLeftAction R A).flip := by
  refine ⟨fun x a ↦ by simp [mul_comm], fun a x ↦ ?_, fun a b x ↦ ?_⟩
  · simpa only [LinearMap.flip_apply, regLeftAction_apply, mul_comm x a] using
      isLeftAction_regLeftAction R A a x
  · have h5 := mul_mul_mul_apply R a a b x
    simp only [regLeftAction_apply]
    rw [h5, two_smul]
    abel

end RegularBimodule

/-! ### 4. Abelian Jordan Algebra Wrapper -/

/-- Type synonym equipping an `R`-module `M` with trivial multiplication `x * y = 0`, making it an
abelian commutative Jordan `R`-algebra. -/
@[ext]
structure Abelian (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

namespace Abelian

section AlgebraStructure

variable {R M : Type*}

/-- Zero element `⟨0⟩` of `Abelian M`. -/
instance [Zero M] : Zero (Abelian M) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `Abelian M`. -/
instance [Zero M] : Inhabited (Abelian M) := ⟨0⟩

/-- Componentwise addition on `Abelian M`. -/
instance [Add M] : Add (Abelian M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Componentwise negation on `Abelian M`. -/
instance [Neg M] : Neg (Abelian M) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Componentwise subtraction on `Abelian M`. -/
instance [Sub M] : Sub (Abelian M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Trivial multiplication `x * y = 0` on `Abelian M`. -/
instance [Zero M] : Mul (Abelian M) := ⟨fun _ _ ↦ ⟨0⟩⟩

/-- Componentwise scalar multiplication on `Abelian M`. -/
instance {S : Type*} [SMul S M] : SMul S (Abelian M) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero M] : (0 : Abelian M).val = 0 := rfl

@[simp, grind =] theorem add_val [Add M] (x y : Abelian M) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val [Neg M] (x : Abelian M) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val [Sub M] (x y : Abelian M) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S) (x : Abelian M) :
    (s • x).val = s • x.val := rfl

@[simp, grind =] theorem mul_eq_zero [Zero M] (x y : Abelian M) : x * y = 0 := rfl

section AddGroup

variable [AddCommGroup M]

/-- Abelian commutative nonassociative ring structure on `Abelian M` with diamond-free
`nsmul`/`zsmul`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (Abelian M) where
  add_assoc _ _ _ := Abelian.ext (add_assoc _ _ _)
  zero_add _ := Abelian.ext (zero_add _)
  add_zero _ := Abelian.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := Abelian.ext (zero_nsmul x.val)
  nsmul_succ n x := Abelian.ext (succ_nsmul x.val n)
  zsmul := (· • ·)
  zsmul_zero' x := Abelian.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := Abelian.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := Abelian.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := Abelian.ext (neg_add_cancel _)
  add_comm _ _ := Abelian.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Abelian.ext (sub_eq_add_neg _ _)
  left_distrib _ _ _ := Abelian.ext (by simp)
  right_distrib _ _ _ := Abelian.ext (by simp)
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_comm _ _ := rfl

/-- Trivial multiplication makes `Abelian M` a commutative Jordan algebra. -/
instance instIsCommJordan : IsCommJordan (Abelian M) where
  lmul_comm_rmul_rmul _ _ := by simp

variable [CommRing R] [Module R M]

/-- `R`-module structure on `Abelian M` induced componentwise from `M`. -/
instance instModule : Module R (Abelian M) where
  one_smul _ := Abelian.ext (one_smul _ _)
  mul_smul _ _ _ := Abelian.ext (mul_smul _ _ _)
  smul_zero _ := Abelian.ext (smul_zero _)
  smul_add _ _ _ := Abelian.ext (smul_add _ _ _)
  add_smul _ _ _ := Abelian.ext (add_smul _ _ _)
  zero_smul x := Abelian.ext (zero_smul R x.val)

/-- Left scalar associativity for `Abelian M` over `R`. -/
instance instIsScalarTower : IsScalarTower R (Abelian M) (Abelian M) where
  smul_assoc _ _ _ := Abelian.ext (by simp)

/-- Right scalar commutativity for `Abelian M` over `R`. -/
instance instSMulCommClass : SMulCommClass R (Abelian M) (Abelian M) where
  smul_comm _ _ _ := Abelian.ext (by simp)

variable (R M) in
/-- Canonical `R`-linear equivalence `Abelian M ≃ₗ[R] M`. -/
def toLinearEquiv : Abelian M ≃ₗ[R] M where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toLinearEquiv_apply (x : Abelian M) :
    toLinearEquiv R M x = x.val := rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (x : M) :
    ((toLinearEquiv R M).symm x).val = x := rfl

end AddGroup

end AlgebraStructure

end Abelian

/-! ### 5. Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: on the nonassociative simple spin factor `SpinFactor
(dotBilin ℚ)`, the dual action `dualLeftAction ℚ (SpinFactor (dotBilin ℚ))` is a nonzero left
Jordan action, and `(regLeftAction ℚ _, (regLeftAction ℚ _).flip)` is a nonzero Jordan
bimodule. -/
theorem exists_nonzero_isLeftAction_dual_spinFactor_rat :
    ∃ (l : SpinFactor (dotBilin ℚ) →ₗ[ℚ]
        Module.Dual ℚ (SpinFactor (dotBilin ℚ)) →ₗ[ℚ]
        Module.Dual ℚ (SpinFactor (dotBilin ℚ))),
      l ≠ 0 ∧ IsLeftAction l ∧
      IsBimodule (regLeftAction ℚ (SpinFactor (dotBilin ℚ)))
        (regLeftAction ℚ (SpinFactor (dotBilin ℚ))).flip := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let ψ : Module.Dual ℚ (SpinFactor (dotBilin ℚ)) :=
    { toFun := fun x ↦ x.scalar
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨dualLeftAction ℚ _, fun h0 ↦ ?_, isLeftAction_dualLeftAction ℚ _,
    isBimodule_reg ℚ _⟩
  have hev := LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun h0 1) ψ) 1
  simp [ψ] at hev

/-- Negative `[Nontrivial]` witness: not every bilinear map on a Jordan algebra satisfies
`IsLeftAction` or `IsRightAction`. -/
theorem exists_not_isLeftAction_spinFactor_rat :
    ∃ (l : SpinFactor (dotBilin ℚ) →ₗ[ℚ]
        SpinFactor (dotBilin ℚ) →ₗ[ℚ] SpinFactor (dotBilin ℚ)),
      ¬ IsLeftAction l ∧ ¬ IsRightAction l.flip := by
  let proj : SpinFactor (dotBilin ℚ) →ₗ[ℚ] SpinFactor (dotBilin ℚ) :=
    { toFun := fun x ↦ ⟨0, (x.scalar, x.vec.1)⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let l : SpinFactor (dotBilin ℚ) →ₗ[ℚ]
      SpinFactor (dotBilin ℚ) →ₗ[ℚ] SpinFactor (dotBilin ℚ) :=
    LinearMap.mul ℚ (SpinFactor (dotBilin ℚ)) ∘ₗ proj
  have hl : ¬ IsLeftAction l := by
    intro h
    have hx := h ⟨1, (1, 1)⟩ ⟨0, (1, 0)⟩
    have hsnd := congrArg (fun z : SpinFactor (dotBilin ℚ) ↦ z.vec.2) hx
    simp [l, proj] at hsnd
  exact ⟨l, hl, fun hr ↦ hl ((isLeftAction_iff_isRightAction_flip l).mpr hr)⟩

/-- Negative `[Nontrivial]` witness separating `IsLeftAction` from `IsBimodule`:
on `ℚ` (viewed as a commutative Jordan `ℚ`-algebra), the scalar-scaled action
`l a x = 2 * a * x` satisfies `IsLeftAction l` and symmetry `r = l.flip`, yet violates the third
Jordan bimodule identity `(bim3)`. -/
theorem exists_isLeftAction_not_isBimodule_rat :
    ∃ (l : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ),
      IsLeftAction l ∧ ¬ IsBimodule l l.flip := by
  let l : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun a x ↦ 2 * a * x)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
  have hl : IsLeftAction l := by
    intro a x
    simp only [l, LinearMap.mk₂_apply]
    ring
  refine ⟨l, hl, fun hbim ↦ ?_⟩
  have h3 := hbim.bim3 1 1 1
  simp only [l, LinearMap.mk₂_apply] at h3
  rw [smul_eq_mul] at h3
  norm_num at h3

end Witnesses

end CommJordan
