module

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import Mathlib.Algebra.DualNumber

/-!
# Symmetric Dendriform, Zinbiel, and Tridendriform Algebras

This module develops symmetric (commutative) dendriform algebras, Loday's Zinbiel (dual Leibniz)
algebras and their morphisms, and Loday–Ronco tridendriform algebras over commutative semirings,
establishing the canonical equivalence between Zinbiel and symmetric dendriform algebras and their
homomorphisms, the left and right dendriform foldings of tridendriform algebras, total
associativity, and nontrivial positive and negative witnesses on dual numbers, product rings, and
$\mathbb{Z}$.

## Main declarations

- `DendriformAlgebra.IsSymmetric`, `IsZinbielOp`, `ZinbielAlgebra`,
  `ZinbielAlgebra.toDendriformAlgebra`, `ZinbielAlgebra.equivSymmetricDendriform`: symmetric
  dendriform algebras, Zinbiel algebras, and their canonical bijection.
- `IsZinbielHom`, `ZinbielHom`, `ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff`,
  `DendriformAlgebra.IsSymmetric.isDendriformHom_iff_isZinbielHom`,
  `ZinbielHom.equivDendriformHom`: unbundled and bundled Zinbiel homomorphisms and their canonical
  equivalence with symmetric dendriform homomorphisms.
- `IsTridendriformTriple`, `TridendriformAlgebra`, `TridendriformAlgebra.toLeftDendriform`,
  `TridendriformAlgebra.toRightDendriform`, `TridendriformAlgebra.totalMul_assoc`,
  `DendriformAlgebra.toTridendriformAlgebra`: Loday–Ronco tridendriform algebras, left and right
  dendriform foldings, total associativity, and zero-dot embedding of dendriform algebras.
- `DualNumber.zinbielAlgebra`, `DualNumber.dendriformAlgebra`, `DualNumber.tridendriformAlgebra`,
  `Prod.not_isSymmetric_fstProjDendriformAlgebra`, `not_isZinbielOp_int_mul`,
  `not_isTridendriformTriple_int_mul`, `not_isZinbielHom_two_smul_id_dualNumber`,
  `not_isDendriformHom_two_smul_id_dualNumber`: `[Nontrivial]` positive and negative witnesses.

## References

* Manuel Ceballos, David A. Towers, *Abelian subalgebras and ideals of maximal dimension in
  Zinbiel algebras*, arXiv:2202.03214 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 3. Symmetric dendriform and Zinbiel algebras and morphisms -/

section ZinbielSemiring

variable {R A B C : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]

/-- An $R$-bilinear operation `prec` ($\prec$) on an $R$-module $A$ over a commutative semiring $R$
is a Zinbiel (dual Leibniz) operation if $(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$ for
all $x, y, z \in A$. -/
def IsZinbielOp (prec : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A, prec (prec x y) z = prec x (prec y z + prec z y)

theorem isZinbielOp_def (prec : A →ₗ[R] A →ₗ[R] A) :
    IsZinbielOp prec = ∀ x y z : A, prec (prec x y) z = prec x (prec y z + prec z y) := rfl

@[simp, grind =] lemma isZinbielOp_iff {prec : A →ₗ[R] A →ₗ[R] A} :
    IsZinbielOp prec ↔ ∀ x y z : A, prec (prec x y) z = prec x (prec y z + prec z y) := Iff.rfl

/-- The zero bilinear operation is a Zinbiel operation. -/
theorem isZinbielOp_zero : IsZinbielOp (0 : A →ₗ[R] A →ₗ[R] A) := fun _ _ _ ↦ rfl

/-- Scaling a Zinbiel operation by $r \in R$ preserves `IsZinbielOp`. -/
theorem IsZinbielOp.smul {prec : A →ₗ[R] A →ₗ[R] A} (h : IsZinbielOp prec) (r : R) :
    IsZinbielOp (r • prec) := by
  intro x y z
  simp only [LinearMap.smul_apply, ← smul_add, map_smul, h x y z]

/-- Every Zinbiel operation `prec` together with `prec.flip` forms a dendriform pair. -/
theorem IsZinbielOp.isDendriformPair {prec : A →ₗ[R] A →ₗ[R] A} (h : IsZinbielOp prec) :
    IsDendriformPair prec prec.flip := by
  refine ⟨fun x y z ↦ h x y z, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.flip_apply]
    rw [h y x z, h y z x, add_comm]
  · simp only [LinearMap.flip_apply]
    rw [h z y x, add_comm]

namespace DendriformAlgebra

/-- A dendriform algebra $D$ is symmetric (commutative dendriform) if $x \succ y = y \prec x$ for
all $x, y \in A$. -/
def IsSymmetric (D : DendriformAlgebra R A) : Prop :=
  ∀ x y : A, D.succ x y = D.prec y x

theorem isSymmetric_def (D : DendriformAlgebra R A) :
    D.IsSymmetric = ∀ x y : A, D.succ x y = D.prec y x := rfl

@[simp, grind =] theorem isSymmetric_iff {D : DendriformAlgebra R A} :
    D.IsSymmetric ↔ ∀ x y : A, D.succ x y = D.prec y x := Iff.rfl

/-- A dendriform algebra coincides with its opposite dendriform algebra if and only if it is
symmetric. -/
theorem op_eq_self_iff {D : DendriformAlgebra R A} :
    D.op = D ↔ D.IsSymmetric := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hs : D.op.succ x y = D.succ x y := by rw [h]
    exact hs.symm
  · ext x y
    · rw [op_prec_apply, h y x]
    · rw [op_succ_apply, ← h x y]

/-- The total multiplication of a symmetric dendriform algebra is commutative. -/
theorem IsSymmetric.totalMul_comm {D : DendriformAlgebra R A} (hD : D.IsSymmetric) (x y : A) :
    D.totalMul x y = D.totalMul y x := by
  rw [totalMul_apply, totalMul_apply, hD x y, hD y x, add_comm]

/-- In any symmetric dendriform algebra, `D.prec` satisfies the Zinbiel identity `IsZinbielOp`. -/
theorem IsSymmetric.isZinbielOp_prec {D : DendriformAlgebra R A} (hD : D.IsSymmetric) :
    IsZinbielOp D.prec :=
  fun x y z ↦ by rw [D.prec_prec x y z, hD y z]

end DendriformAlgebra

variable (R A) in
/-- A Zinbiel (dual Leibniz) algebra structure on an $R$-module $A$ over a commutative semiring $R$,
consisting of an $R$-bilinear operation `prec` ($\prec$) satisfying
$(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$. -/
structure ZinbielAlgebra where
  /-- The Zinbiel binary operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The Zinbiel identity $(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (prec y z + prec z y)

namespace ZinbielAlgebra

/-- Two Zinbiel algebra structures on $A$ are equal if their `prec` operations agree pointwise. -/
@[ext] theorem ext {Z₁ Z₂ : ZinbielAlgebra R A} (h : ∀ x y : A, Z₁.prec x y = Z₂.prec x y) :
    Z₁ = Z₂ := by
  rcases Z₁ with ⟨p₁, h₁⟩
  rcases Z₂ with ⟨p₂, h₂⟩
  obtain rfl : p₁ = p₂ := LinearMap.ext₂ h
  rfl

/-- Zinbiel identity $(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$. -/
theorem prec_prec (Z : ZinbielAlgebra R A) (x y z : A) :
    Z.prec (Z.prec x y) z = Z.prec x (Z.prec y z + Z.prec z y) := Z.prec_prec' x y z

/-- The underlying bilinear map of a `ZinbielAlgebra` satisfies `IsZinbielOp`. -/
theorem isZinbielOp (Z : ZinbielAlgebra R A) : IsZinbielOp Z.prec := Z.prec_prec'

/-- Constructs a `ZinbielAlgebra` from an $R$-bilinear map satisfying `IsZinbielOp`. -/
def ofIsZinbielOp (prec : A →ₗ[R] A →ₗ[R] A) (h : IsZinbielOp prec) : ZinbielAlgebra R A where
  prec := prec
  prec_prec' := h

theorem ofIsZinbielOp_def (prec : A →ₗ[R] A →ₗ[R] A) (h : IsZinbielOp prec) :
    ofIsZinbielOp prec h = ⟨prec, h⟩ := rfl

@[simp, grind =] theorem ofIsZinbielOp_prec (prec : A →ₗ[R] A →ₗ[R] A) (h : IsZinbielOp prec) :
    (ofIsZinbielOp prec h).prec = prec := rfl

@[grind =]
theorem ofIsZinbielOp_prec_apply (prec : A →ₗ[R] A →ₗ[R] A) (h : IsZinbielOp prec) (x y : A) :
    (ofIsZinbielOp prec h).prec x y = prec x y := rfl

/-- Trivial Zinbiel algebra structure on $A$ with $\prec = 0$. -/
instance instZero : Zero (ZinbielAlgebra R A) := ⟨ofIsZinbielOp 0 isZinbielOp_zero⟩

/-- Default inhabited instance on `ZinbielAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (ZinbielAlgebra R A) := ⟨0⟩

@[simp, grind =] theorem zero_prec : (0 : ZinbielAlgebra R A).prec = 0 := rfl

@[grind =] theorem zero_prec_apply (x y : A) : (0 : ZinbielAlgebra R A).prec x y = 0 := rfl

/-- Scalar action of $R$ on `ZinbielAlgebra R A` scaling `prec` by $r \in R$. -/
instance instMulAction : MulAction R (ZinbielAlgebra R A) where
  smul r Z := ofIsZinbielOp (r • Z.prec) (Z.isZinbielOp.smul r)
  one_smul Z := ext fun x y ↦ one_smul R (Z.prec x y)
  mul_smul r s Z := ext fun x y ↦ mul_smul r s (Z.prec x y)

@[simp, grind =] theorem smul_prec_apply (r : R) (Z : ZinbielAlgebra R A) (x y : A) :
    (r • Z).prec x y = r • Z.prec x y := rfl

/-- Canonical symmetric dendriform algebra associated to a Zinbiel algebra $Z$, with
$x \prec y = Z.\mathrm{prec}(x, y)$ and $x \succ y = Z.\mathrm{prec}(y, x)$. -/
def toDendriformAlgebra (Z : ZinbielAlgebra R A) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair Z.prec Z.prec.flip Z.isZinbielOp.isDendriformPair

theorem toDendriformAlgebra_def (Z : ZinbielAlgebra R A) :
    Z.toDendriformAlgebra =
      DendriformAlgebra.ofIsDendriformPair Z.prec Z.prec.flip Z.isZinbielOp.isDendriformPair := rfl

@[simp, grind =] theorem toDendriformAlgebra_prec_apply (Z : ZinbielAlgebra R A) (x y : A) :
    Z.toDendriformAlgebra.prec x y = Z.prec x y := rfl

@[simp, grind =] theorem toDendriformAlgebra_succ_apply (Z : ZinbielAlgebra R A) (x y : A) :
    Z.toDendriformAlgebra.succ x y = Z.prec y x := rfl

/-- The dendriform algebra associated to a Zinbiel algebra is symmetric. -/
theorem isSymmetric_toDendriformAlgebra (Z : ZinbielAlgebra R A) :
    Z.toDendriformAlgebra.IsSymmetric := fun _ _ ↦ rfl

/-- Total commutative associative multiplication $x *_Z y = x \prec y + y \prec x$ of a Zinbiel
algebra $Z$. -/
def totalMul (Z : ZinbielAlgebra R A) : A →ₗ[R] A →ₗ[R] A := Z.prec + Z.prec.flip

theorem totalMul_def (Z : ZinbielAlgebra R A) :
    Z.totalMul = Z.prec + Z.prec.flip := rfl

@[simp, grind =] theorem totalMul_apply (Z : ZinbielAlgebra R A) (x y : A) :
    Z.totalMul x y = Z.prec x y + Z.prec y x := rfl

@[grind =] theorem toDendriformAlgebra_totalMul (Z : ZinbielAlgebra R A) :
    Z.toDendriformAlgebra.totalMul = Z.totalMul := rfl

/-- Commutativity of the total multiplication $x *_Z y = x \prec y + y \prec x$ of a Zinbiel
algebra. -/
theorem totalMul_comm (Z : ZinbielAlgebra R A) (x y : A) :
    Z.totalMul x y = Z.totalMul y x :=
  add_comm (Z.prec x y) (Z.prec y x)

/-- Associativity of the total multiplication $x *_Z y = x \prec y + y \prec x$ of a Zinbiel
algebra. -/
theorem totalMul_assoc (Z : ZinbielAlgebra R A) (x y z : A) :
    Z.totalMul (Z.totalMul x y) z = Z.totalMul x (Z.totalMul y z) :=
  Z.toDendriformAlgebra.totalMul_assoc x y z

end ZinbielAlgebra

namespace DendriformAlgebra.IsSymmetric

/-- Extracts the underlying `ZinbielAlgebra` from a symmetric dendriform algebra. -/
def zinbielAlgebra {D : DendriformAlgebra R A} (hD : D.IsSymmetric) : ZinbielAlgebra R A :=
  ZinbielAlgebra.ofIsZinbielOp D.prec hD.isZinbielOp_prec

theorem zinbielAlgebra_def {D : DendriformAlgebra R A} (hD : D.IsSymmetric) :
    hD.zinbielAlgebra = ZinbielAlgebra.ofIsZinbielOp D.prec hD.isZinbielOp_prec := rfl

@[simp, grind =] theorem zinbielAlgebra_prec {D : DendriformAlgebra R A} (hD : D.IsSymmetric) :
    hD.zinbielAlgebra.prec = D.prec := rfl

@[simp, grind =]
theorem toDendriformAlgebra_zinbielAlgebra {D : DendriformAlgebra R A} (hD : D.IsSymmetric) :
    hD.zinbielAlgebra.toDendriformAlgebra = D :=
  DendriformAlgebra.ext (fun _ _ ↦ rfl) fun x y ↦ (hD x y).symm

end DendriformAlgebra.IsSymmetric

namespace ZinbielAlgebra

/-- Canonical bijection between Zinbiel algebra structures on $A$ and symmetric dendriform algebra
structures on $A$. -/
def equivSymmetricDendriform :
    ZinbielAlgebra R A ≃ {D : DendriformAlgebra R A // D.IsSymmetric} where
  toFun Z := ⟨Z.toDendriformAlgebra, Z.isSymmetric_toDendriformAlgebra⟩
  invFun D := D.property.zinbielAlgebra
  left_inv Z := by ext x y; rfl
  right_inv D := Subtype.ext D.property.toDendriformAlgebra_zinbielAlgebra

theorem equivSymmetricDendriform_def :
    (equivSymmetricDendriform :
      ZinbielAlgebra R A ≃ {D : DendriformAlgebra R A // D.IsSymmetric}) =
      ⟨fun Z ↦ ⟨Z.toDendriformAlgebra, Z.isSymmetric_toDendriformAlgebra⟩,
        fun D ↦ D.property.zinbielAlgebra,
        fun Z ↦ by ext x y; rfl,
        fun D ↦ Subtype.ext D.property.toDendriformAlgebra_zinbielAlgebra⟩ := rfl

@[simp, grind =] theorem coe_equivSymmetricDendriform_apply (Z : ZinbielAlgebra R A) :
    (equivSymmetricDendriform Z : DendriformAlgebra R A) = Z.toDendriformAlgebra := rfl

@[simp, grind =] theorem equivSymmetricDendriform_symm_apply
    (D : {D : DendriformAlgebra R A // D.IsSymmetric}) :
    equivSymmetricDendriform.symm D = D.property.zinbielAlgebra := rfl

end ZinbielAlgebra

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines two $R$-bilinear
operations `prec₁` on $A$ and `prec₂` on $B$, i.e., $f(x \prec_1 y) = f(x) \prec_2 f(y)$. -/
def IsZinbielHom (prec₁ : A →ₗ[R] A →ₗ[R] A) (prec₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  ∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)

theorem isZinbielHom_def (prec₁ : A →ₗ[R] A →ₗ[R] A) (prec₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsZinbielHom prec₁ prec₂ f = ∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y) := rfl

/-- Definitional characterization of `IsZinbielHom`: an $R$-linear map $f : A \to_R B$ satisfies
`IsZinbielHom prec₁ prec₂ f` if and only if $f(x \prec_1 y) = f(x) \prec_2 f(y)$ for all
$x, y \in A$. -/
@[simp, grind =]
lemma isZinbielHom_iff {prec₁ : A →ₗ[R] A →ₗ[R] A} {prec₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsZinbielHom prec₁ prec₂ f ↔ ∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y) := Iff.rfl

/-- The zero $R$-linear map satisfies `IsZinbielHom` between any two $R$-bilinear operations. -/
theorem isZinbielHom_zero (prec₁ : A →ₗ[R] A →ₗ[R] A) (prec₂ : B →ₗ[R] B →ₗ[R] B) :
    IsZinbielHom prec₁ prec₂ (0 : A →ₗ[R] B) := fun _ _ ↦ (prec₂.map_zero₂ 0).symm

/-- The identity $R$-linear map satisfies `IsZinbielHom` for any $R$-bilinear operation. -/
theorem isZinbielHom_id (prec : A →ₗ[R] A →ₗ[R] A) :
    IsZinbielHom prec prec (LinearMap.id : A →ₗ[R] A) := fun _ _ ↦ rfl

/-- Composition of $R$-linear maps preserves `IsZinbielHom`. -/
theorem IsZinbielHom.comp {prec₁ : A →ₗ[R] A →ₗ[R] A} {prec₂ : B →ₗ[R] B →ₗ[R] B}
    {prec₃ : C →ₗ[R] C →ₗ[R] C} {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsZinbielHom prec₂ prec₃ g) (hf : IsZinbielHom prec₁ prec₂ f) :
    IsZinbielHom prec₁ prec₃ (g.comp f) :=
  fun x y ↦ by rw [LinearMap.comp_apply, hf x y, hg (f x) (f y)]; rfl

/-- Between symmetric dendriform algebras $D_1$ and $D_2$, an $R$-linear map $f : A \to_R B$ is a
dendriform homomorphism if and only if it is a Zinbiel homomorphism for their `prec` operations. -/
theorem DendriformAlgebra.IsSymmetric.isDendriformHom_iff_isZinbielHom
    {D₁ : DendriformAlgebra R A} {D₂ : DendriformAlgebra R B}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) {f : A →ₗ[R] B} :
    IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f ↔ IsZinbielHom D₁.prec D₂.prec f := by
  rw [isDendriformHom_iff, isZinbielHom_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x y ↦ ?_⟩⟩
  rw [h₁ x y, h y x, ← h₂ (f x) (f y)]

/-- An $R$-linear map $f : A \to_R B$ is a dendriform homomorphism between the symmetric dendriform
algebras associated to Zinbiel algebras $Z_1$ and $Z_2$ if and only if $f$ is a Zinbiel
homomorphism from $Z_1$ to $Z_2$. -/
theorem ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} {f : A →ₗ[R] B} :
    IsDendriformHom Z₁.toDendriformAlgebra.prec Z₁.toDendriformAlgebra.succ
      Z₂.toDendriformAlgebra.prec Z₂.toDendriformAlgebra.succ f ↔
      IsZinbielHom Z₁.prec Z₂.prec f :=
  Z₁.isSymmetric_toDendriformAlgebra.isDendriformHom_iff_isZinbielHom
    Z₂.isSymmetric_toDendriformAlgebra

/-- Bundled $R$-linear homomorphism between Zinbiel algebras $Z_1$ on $A$ and $Z_2$ on $B$,
preserving the Zinbiel operation `prec`. -/
structure ZinbielHom (Z₁ : ZinbielAlgebra R A) (Z₂ : ZinbielAlgebra R B)
    extends A →ₗ[R] B where
  /-- Compatibility with the Zinbiel operation $\prec$. -/
  map_prec' : ∀ x y : A, toFun (Z₁.prec x y) = Z₂.prec (toFun x) (toFun y)

namespace ZinbielHom

variable {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} {Z₃ : ZinbielAlgebra R C}

attribute [coe] ZinbielHom.toLinearMap

/-- Function-like coercion from `ZinbielHom Z₁ Z₂` to functions $A \to B$. -/
instance instFunLike : FunLike (ZinbielHom Z₁ Z₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _⟩
    rcases g with ⟨gₗ, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

/-- $R$-linear map class instance on `ZinbielHom Z₁ Z₂`. -/
instance instLinearMapClass : LinearMapClass (ZinbielHom Z₁ Z₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `ZinbielHom Z₁ Z₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (ZinbielHom Z₁ Z₂) (A →ₗ[R] B) where
  coe := ZinbielHom.toLinearMap

/-- Two Zinbiel homomorphisms are equal if they agree at every element of $A$. -/
@[ext] theorem ext {f g : ZinbielHom Z₁ Z₂} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp, norm_cast] theorem coe_toLinearMap (f : ZinbielHom Z₁ Z₂) : ⇑f.toLinearMap = f := rfl

theorem toLinearMap_apply (f : ZinbielHom Z₁ Z₂) (x : A) : f.toLinearMap x = f x := rfl

@[simp, grind =] theorem mk_apply (f : A →ₗ[R] B)
    (hprec : ∀ x y : A, f (Z₁.prec x y) = Z₂.prec (f x) (f y)) (x : A) :
    (ZinbielHom.mk f hprec) x = f x := rfl

@[simp, grind =] theorem map_prec (f : ZinbielHom Z₁ Z₂) (x y : A) :
    f (Z₁.prec x y) = Z₂.prec (f x) (f y) := f.map_prec' x y

/-- Every Zinbiel homomorphism preserves the symmetrized associative multiplication `totalMul`. -/
@[grind =] theorem map_totalMul (f : ZinbielHom Z₁ Z₂) (x y : A) :
    f (Z₁.totalMul x y) = Z₂.totalMul (f x) (f y) := by
  rw [ZinbielAlgebra.totalMul_apply, map_add, map_prec, map_prec, ZinbielAlgebra.totalMul_apply]

/-- The underlying $R$-linear map of a `ZinbielHom` satisfies `IsZinbielHom`. -/
theorem isZinbielHom (f : ZinbielHom Z₁ Z₂) :
    IsZinbielHom Z₁.prec Z₂.prec f.toLinearMap := f.map_prec

/-- Bundles an $R$-linear map satisfying `IsZinbielHom` as a `ZinbielHom`. -/
def ofIsZinbielHom (f : A →ₗ[R] B) (hf : IsZinbielHom Z₁.prec Z₂.prec f) : ZinbielHom Z₁ Z₂ :=
  ⟨f, hf⟩

theorem ofIsZinbielHom_def (f : A →ₗ[R] B) (hf : IsZinbielHom Z₁.prec Z₂.prec f) :
    ofIsZinbielHom (Z₁ := Z₁) (Z₂ := Z₂) f hf = ⟨f, hf⟩ := rfl

@[simp, grind =]
theorem ofIsZinbielHom_apply (f : A →ₗ[R] B) (hf : IsZinbielHom Z₁.prec Z₂.prec f) (x : A) :
    ofIsZinbielHom (Z₁ := Z₁) (Z₂ := Z₂) f hf x = f x := rfl

@[simp, grind =]
theorem toLinearMap_ofIsZinbielHom (f : A →ₗ[R] B) (hf : IsZinbielHom Z₁.prec Z₂.prec f) :
    (ofIsZinbielHom (Z₁ := Z₁) (Z₂ := Z₂) f hf).toLinearMap = f := rfl

/-- Zero Zinbiel homomorphism sending every element to $0$. -/
instance instZero : Zero (ZinbielHom Z₁ Z₂) :=
  ⟨ofIsZinbielHom 0 (isZinbielHom_zero Z₁.prec Z₂.prec)⟩

/-- Default inhabited instance on `ZinbielHom Z₁ Z₂` given by the zero morphism. -/
instance instInhabited : Inhabited (ZinbielHom Z₁ Z₂) := ⟨0⟩

@[simp, grind =] theorem zero_apply (x : A) : (0 : ZinbielHom Z₁ Z₂) x = 0 := rfl

@[simp, grind =] theorem toLinearMap_zero : (0 : ZinbielHom Z₁ Z₂).toLinearMap = 0 := rfl

variable (Z₁) in
/-- Identity Zinbiel homomorphism on $Z_1$. -/
def id : ZinbielHom Z₁ Z₁ := ofIsZinbielHom LinearMap.id (isZinbielHom_id Z₁.prec)

theorem id_def : id Z₁ = ofIsZinbielHom LinearMap.id (isZinbielHom_id Z₁.prec) := rfl

@[simp, grind =] theorem id_apply (x : A) : id Z₁ x = x := rfl

@[simp, grind =] theorem toLinearMap_id : (id Z₁).toLinearMap = LinearMap.id := rfl

/-- Composition of Zinbiel homomorphisms. -/
def comp (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) : ZinbielHom Z₁ Z₃ :=
  ofIsZinbielHom (g.toLinearMap.comp f.toLinearMap) (g.isZinbielHom.comp f.isZinbielHom)

theorem comp_def (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) :
    g.comp f = ofIsZinbielHom (g.toLinearMap.comp f.toLinearMap)
      (g.isZinbielHom.comp f.isZinbielHom) := rfl

@[simp, grind =] theorem comp_apply (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] theorem toLinearMap_comp (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Associativity of composition of Zinbiel homomorphisms. -/
theorem comp_assoc {E : Type*} [AddCommMonoid E] [Module R E] {Z₄ : ZinbielAlgebra R E}
    (h : ZinbielHom Z₃ Z₄) (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem id_comp (f : ZinbielHom Z₁ Z₂) : (id Z₂).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : ZinbielHom Z₁ Z₂) : f.comp (id Z₁) = f := ext fun _ ↦ rfl

variable (Z₁ Z₂) in
/-- Canonical equivalence between Zinbiel homomorphisms $Z_1 \to Z_2$ and dendriform homomorphisms
$Z_1.\mathrm{toDendriformAlgebra} \to Z_2.\mathrm{toDendriformAlgebra}$. -/
def equivDendriformHom :
    ZinbielHom Z₁ Z₂ ≃ DendriformHom Z₁.toDendriformAlgebra Z₂.toDendriformAlgebra where
  toFun f := DendriformHom.ofIsDendriformHom f.toLinearMap
    (ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff.mpr f.isZinbielHom)
  invFun g := ofIsZinbielHom g.toLinearMap
    (ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff.mp g.isDendriformHom)
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := DendriformHom.ext fun _ ↦ rfl

variable (Z₁ Z₂) in
theorem equivDendriformHom_def :
    equivDendriformHom Z₁ Z₂ =
      ⟨fun f ↦ DendriformHom.ofIsDendriformHom f.toLinearMap
          (ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff.mpr f.isZinbielHom),
        fun g ↦ ofIsZinbielHom g.toLinearMap
          (ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff.mp g.isDendriformHom),
        fun _ ↦ ext fun _ ↦ rfl,
        fun _ ↦ DendriformHom.ext fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equivDendriformHom_apply (f : ZinbielHom Z₁ Z₂) (x : A) :
    equivDendriformHom Z₁ Z₂ f x = f x := rfl

@[simp, grind =] theorem equivDendriformHom_symm_apply
    (g : DendriformHom Z₁.toDendriformAlgebra Z₂.toDendriformAlgebra) (x : A) :
    (equivDendriformHom Z₁ Z₂).symm g x = g x := rfl

@[simp, grind =] theorem toLinearMap_equivDendriformHom (f : ZinbielHom Z₁ Z₂) :
    (equivDendriformHom Z₁ Z₂ f).toLinearMap = f.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_equivDendriformHom_symm
    (g : DendriformHom Z₁.toDendriformAlgebra Z₂.toDendriformAlgebra) :
    ((equivDendriformHom Z₁ Z₂).symm g).toLinearMap = g.toLinearMap := rfl

@[simp, grind =] theorem equivDendriformHom_id :
    equivDendriformHom Z₁ Z₁ (id Z₁) = DendriformHom.id Z₁.toDendriformAlgebra := by
  ext x
  rw [equivDendriformHom_apply, id_apply, DendriformHom.id_apply]

@[simp, grind =] theorem equivDendriformHom_comp (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) :
    equivDendriformHom Z₁ Z₃ (g.comp f) =
      (equivDendriformHom Z₂ Z₃ g).comp (equivDendriformHom Z₁ Z₂ f) := by
  ext x
  rw [equivDendriformHom_apply, comp_apply, DendriformHom.comp_apply,
    equivDendriformHom_apply, equivDendriformHom_apply]

end ZinbielHom

end ZinbielSemiring

/-! ### 4. Loday–Ronco tridendriform algebras -/

section TridendriformSemiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Three $R$-bilinear operations `prec` ($\prec$), `succ` ($\succ$), and `dot` ($\cdot$) on an
$R$-module $A$ over a commutative semiring $R$ form a Loday–Ronco tridendriform triple if they
satisfy the seven tridendriform identities:
1. $(x \prec y) \prec z = x \prec (y \prec z + y \succ z + y \cdot z)$,
2. $(x \succ y) \prec z = x \succ (y \prec z)$,
3. $x \succ (y \succ z) = (x \prec y + x \succ y + x \cdot y) \succ z$,
4. $(x \succ y) \cdot z = x \succ (y \cdot z)$,
5. $(x \prec y) \cdot z = x \cdot (y \succ z)$,
6. $(x \cdot y) \prec z = x \cdot (y \prec z)$,
7. $(x \cdot y) \cdot z = x \cdot (y \cdot z)$. -/
def IsTridendriformTriple (prec succ dot : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
    (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
    (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
    (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
    (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
    (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
    (∀ x y z : A, dot (dot x y) z = dot x (dot y z))

theorem isTridendriformTriple_def (prec succ dot : A →ₗ[R] A →ₗ[R] A) :
    IsTridendriformTriple prec succ dot =
      ((∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
        (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
        (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
        (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
        (∀ x y z : A, dot (dot x y) z = dot x (dot y z))) := rfl

@[simp, grind =] lemma isTridendriformTriple_iff {prec succ dot : A →ₗ[R] A →ₗ[R] A} :
    IsTridendriformTriple prec succ dot ↔
      (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
        (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
        (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
        (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
        (∀ x y z : A, dot (dot x y) z = dot x (dot y z)) := Iff.rfl

/-- The triple of zero bilinear operations forms a tridendriform triple. -/
theorem isTridendriformTriple_zero :
    IsTridendriformTriple (0 : A →ₗ[R] A →ₗ[R] A) 0 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Left folding of a tridendriform triple `(prec, succ, dot)` into the dendriform pair
`(prec + dot, succ)`. -/
theorem IsTridendriformTriple.leftDendriform {prec succ dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsTridendriformTriple prec succ dot) :
    IsDendriformPair (prec + dot) succ := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, map_add]
    rw [h₁ x y z, h₆ x y z, h₅ x y z, h₇ x y z]
    simp only [map_add]
    abel
  · simp only [LinearMap.add_apply, map_add, h₂ x y z, h₄ x y z]
  · rw [h₃ x y z]
    simp only [LinearMap.add_apply, map_add]
    abel

/-- Right folding of a tridendriform triple `(prec, succ, dot)` into the dendriform pair
`(prec, succ + dot)`. -/
theorem IsTridendriformTriple.rightDendriform {prec succ dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsTridendriformTriple prec succ dot) :
    IsDendriformPair prec (succ + dot) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [h₁ x y z]
    simp only [LinearMap.add_apply, map_add]
    abel
  · simp only [LinearMap.add_apply, map_add, h₂ x y z, h₆ x y z]
  · simp only [LinearMap.add_apply, map_add]
    rw [h₃ x y z, ← h₄ x y z, ← h₅ x y z, ← h₇ x y z]
    simp only [map_add, LinearMap.add_apply]
    abel

/-- Every dendriform pair `(prec, succ)` extends to a tridendriform triple `(prec, succ, 0)`. -/
theorem IsDendriformPair.isTridendriformTriple_zero_dot {prec succ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDendriformPair prec succ) :
    IsTridendriformTriple prec succ 0 := by
  rcases h with ⟨h₁, h₂, h₃⟩
  refine ⟨fun x y z ↦ ?_, h₂, fun x y z ↦ ?_, fun x _ _ ↦ ?_,
    fun _ _ _ ↦ rfl, fun _ _ z ↦ ?_, fun _ _ _ ↦ rfl⟩
  · simp only [LinearMap.zero_apply, add_zero, h₁ x y z]
  · simp only [LinearMap.zero_apply, add_zero, h₃ x y z]
  · simp only [LinearMap.zero_apply, map_zero]
  · simp only [LinearMap.zero_apply, prec.map_zero₂ z]

variable (R A) in
/-- A Loday–Ronco tridendriform algebra structure on an $R$-module $A$ over a commutative semiring
$R$, consisting of three $R$-bilinear operations `prec` ($\prec$), `succ` ($\succ$), and `dot`
($\cdot$) satisfying the seven tridendriform identities. -/
structure TridendriformAlgebra where
  /-- The left tridendriform operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The right tridendriform operation $\succ : A \to_R A \to_R A$. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- The middle associative tridendriform operation $\cdot : A \to_R A \to_R A$. -/
  dot : A →ₗ[R] A →ₗ[R] A
  /-- Identity $(x \prec y) \prec z = x \prec (y \prec z + y \succ z + y \cdot z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)
  /-- Identity $(x \succ y) \prec z = x \succ (y \prec z)$. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  /-- Identity $x \succ (y \succ z) = (x \prec y + x \succ y + x \cdot y) \succ z$. -/
  succ_succ' : ∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z
  /-- Identity $(x \succ y) \cdot z = x \succ (y \cdot z)$. -/
  dot_succ' : ∀ x y z : A, dot (succ x y) z = succ x (dot y z)
  /-- Identity $(x \prec y) \cdot z = x \cdot (y \succ z)$. -/
  dot_prec' : ∀ x y z : A, dot (prec x y) z = dot x (succ y z)
  /-- Identity $(x \cdot y) \prec z = x \cdot (y \prec z)$. -/
  prec_dot' : ∀ x y z : A, prec (dot x y) z = dot x (prec y z)
  /-- Associativity of the middle operation $(x \cdot y) \cdot z = x \cdot (y \cdot z)$. -/
  dot_dot' : ∀ x y z : A, dot (dot x y) z = dot x (dot y z)

namespace TridendriformAlgebra

/-- Two tridendriform algebra structures on $A$ are equal if their `prec`, `succ`, and `dot`
operations agree pointwise. -/
@[ext] theorem ext {T₁ T₂ : TridendriformAlgebra R A}
    (hprec : ∀ x y : A, T₁.prec x y = T₂.prec x y)
    (hsucc : ∀ x y : A, T₁.succ x y = T₂.succ x y)
    (hdot : ∀ x y : A, T₁.dot x y = T₂.dot x y) : T₁ = T₂ := by
  rcases T₁ with ⟨p₁, s₁, d₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩
  rcases T₂ with ⟨p₂, s₂, d₂, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩
  obtain rfl : p₁ = p₂ := LinearMap.ext₂ hprec
  obtain rfl : s₁ = s₂ := LinearMap.ext₂ hsucc
  obtain rfl : d₁ = d₂ := LinearMap.ext₂ hdot
  rfl

/-- Identity $(x \prec y) \prec z = x \prec (y \prec z + y \succ z + y \cdot z)$. -/
theorem prec_prec (T : TridendriformAlgebra R A) (x y z : A) :
    T.prec (T.prec x y) z = T.prec x (T.prec y z + T.succ y z + T.dot y z) := T.prec_prec' x y z

/-- Identity $(x \succ y) \prec z = x \succ (y \prec z)$. -/
theorem prec_succ (T : TridendriformAlgebra R A) (x y z : A) :
    T.prec (T.succ x y) z = T.succ x (T.prec y z) := T.prec_succ' x y z

/-- Identity $x \succ (y \succ z) = (x \prec y + x \succ y + x \cdot y) \succ z$. -/
theorem succ_succ (T : TridendriformAlgebra R A) (x y z : A) :
    T.succ x (T.succ y z) = T.succ (T.prec x y + T.succ x y + T.dot x y) z := T.succ_succ' x y z

/-- Identity $(x \succ y) \cdot z = x \succ (y \cdot z)$. -/
theorem dot_succ (T : TridendriformAlgebra R A) (x y z : A) :
    T.dot (T.succ x y) z = T.succ x (T.dot y z) := T.dot_succ' x y z

/-- Identity $(x \prec y) \cdot z = x \cdot (y \succ z)$. -/
theorem dot_prec (T : TridendriformAlgebra R A) (x y z : A) :
    T.dot (T.prec x y) z = T.dot x (T.succ y z) := T.dot_prec' x y z

/-- Identity $(x \cdot y) \prec z = x \cdot (y \prec z)$. -/
theorem prec_dot (T : TridendriformAlgebra R A) (x y z : A) :
    T.prec (T.dot x y) z = T.dot x (T.prec y z) := T.prec_dot' x y z

/-- Associativity $(x \cdot y) \cdot z = x \cdot (y \cdot z)$ of `T.dot`. -/
theorem dot_dot (T : TridendriformAlgebra R A) (x y z : A) :
    T.dot (T.dot x y) z = T.dot x (T.dot y z) := T.dot_dot' x y z

/-- The underlying operations `(T.prec, T.succ, T.dot)` satisfy `IsTridendriformTriple`. -/
theorem isTridendriformTriple (T : TridendriformAlgebra R A) :
    IsTridendriformTriple T.prec T.succ T.dot :=
  ⟨T.prec_prec', T.prec_succ', T.succ_succ', T.dot_succ', T.dot_prec', T.prec_dot', T.dot_dot'⟩

/-- Constructs a `TridendriformAlgebra` from three $R$-bilinear operations satisfying
`IsTridendriformTriple`. -/
def ofIsTridendriformTriple (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) : TridendriformAlgebra R A :=
  ⟨prec, succ, dot, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem ofIsTridendriformTriple_def (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) :
    ofIsTridendriformTriple prec succ dot h =
      ⟨prec, succ, dot, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2⟩ := rfl

@[simp, grind =] theorem ofIsTridendriformTriple_prec (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).prec = prec := rfl

@[simp, grind =] theorem ofIsTridendriformTriple_succ (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).succ = succ := rfl

@[simp, grind =] theorem ofIsTridendriformTriple_dot (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).dot = dot := rfl

@[grind =] theorem ofIsTridendriformTriple_prec_apply (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) (x y : A) :
    (ofIsTridendriformTriple prec succ dot h).prec x y = prec x y := rfl

@[grind =] theorem ofIsTridendriformTriple_succ_apply (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) (x y : A) :
    (ofIsTridendriformTriple prec succ dot h).succ x y = succ x y := rfl

@[grind =] theorem ofIsTridendriformTriple_dot_apply (prec succ dot : A →ₗ[R] A →ₗ[R] A)
    (h : IsTridendriformTriple prec succ dot) (x y : A) :
    (ofIsTridendriformTriple prec succ dot h).dot x y = dot x y := rfl

/-- Trivial tridendriform algebra structure on $A$ with $\prec = 0$, $\succ = 0$, and
$\cdot = 0$. -/
instance instZero : Zero (TridendriformAlgebra R A) :=
  ⟨ofIsTridendriformTriple 0 0 0 isTridendriformTriple_zero⟩

/-- Default inhabited instance on `TridendriformAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (TridendriformAlgebra R A) := ⟨0⟩

@[simp, grind =] theorem zero_prec : (0 : TridendriformAlgebra R A).prec = 0 := rfl

@[simp, grind =] theorem zero_succ : (0 : TridendriformAlgebra R A).succ = 0 := rfl

@[simp, grind =] theorem zero_dot : (0 : TridendriformAlgebra R A).dot = 0 := rfl

/-- Total multiplication $x *_T y = x \prec y + x \succ y + x \cdot y$ of a tridendriform algebra
$T$. -/
def totalMul (T : TridendriformAlgebra R A) : A →ₗ[R] A →ₗ[R] A := T.prec + T.succ + T.dot

theorem totalMul_def (T : TridendriformAlgebra R A) :
    T.totalMul = T.prec + T.succ + T.dot := rfl

@[simp, grind =] theorem totalMul_apply (T : TridendriformAlgebra R A) (x y : A) :
    T.totalMul x y = T.prec x y + T.succ x y + T.dot x y := rfl

/-- Left dendriform folding of a tridendriform algebra $T$, with left operation $T.\mathrm{prec} +
T.\mathrm{dot}$ and right operation $T.\mathrm{succ}$. -/
def toLeftDendriform (T : TridendriformAlgebra R A) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair (T.prec + T.dot) T.succ
    T.isTridendriformTriple.leftDendriform

theorem toLeftDendriform_def (T : TridendriformAlgebra R A) :
    T.toLeftDendriform = DendriformAlgebra.ofIsDendriformPair (T.prec + T.dot) T.succ
      T.isTridendriformTriple.leftDendriform := rfl

@[simp, grind =] theorem toLeftDendriform_prec_apply (T : TridendriformAlgebra R A) (x y : A) :
    T.toLeftDendriform.prec x y = T.prec x y + T.dot x y := rfl

@[simp, grind =] theorem toLeftDendriform_succ_apply (T : TridendriformAlgebra R A) (x y : A) :
    T.toLeftDendriform.succ x y = T.succ x y := rfl

/-- Right dendriform folding of a tridendriform algebra $T$, with left operation $T.\mathrm{prec}$
and right operation $T.\mathrm{succ} + T.\mathrm{dot}$. -/
def toRightDendriform (T : TridendriformAlgebra R A) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair T.prec (T.succ + T.dot)
    T.isTridendriformTriple.rightDendriform

theorem toRightDendriform_def (T : TridendriformAlgebra R A) :
    T.toRightDendriform = DendriformAlgebra.ofIsDendriformPair T.prec (T.succ + T.dot)
      T.isTridendriformTriple.rightDendriform := rfl

@[simp, grind =] theorem toRightDendriform_prec_apply (T : TridendriformAlgebra R A) (x y : A) :
    T.toRightDendriform.prec x y = T.prec x y := rfl

@[simp, grind =] theorem toRightDendriform_succ_apply (T : TridendriformAlgebra R A) (x y : A) :
    T.toRightDendriform.succ x y = T.succ x y + T.dot x y := rfl

@[grind =] theorem toLeftDendriform_totalMul (T : TridendriformAlgebra R A) :
    T.toLeftDendriform.totalMul = T.totalMul := by
  ext x y
  simp only [DendriformAlgebra.totalMul_apply, toLeftDendriform_prec_apply,
    toLeftDendriform_succ_apply, totalMul_apply]
  abel

@[grind =] theorem toRightDendriform_totalMul (T : TridendriformAlgebra R A) :
    T.toRightDendriform.totalMul = T.totalMul := by
  ext x y
  simp only [DendriformAlgebra.totalMul_apply, toRightDendriform_prec_apply,
    toRightDendriform_succ_apply, totalMul_apply]
  abel

/-- Loday–Ronco total associativity theorem: the total multiplication
$x *_T y = x \prec y + x \succ y + x \cdot y$ of any tridendriform algebra $T$ is associative. -/
theorem totalMul_assoc (T : TridendriformAlgebra R A) (x y z : A) :
    T.totalMul (T.totalMul x y) z = T.totalMul x (T.totalMul y z) := by
  rw [← T.toLeftDendriform_totalMul]
  exact T.toLeftDendriform.totalMul_assoc x y z

end TridendriformAlgebra

namespace DendriformAlgebra

/-- Canonical embedding of a dendriform algebra $D$ as a tridendriform algebra with `dot = 0`. -/
def toTridendriformAlgebra (D : DendriformAlgebra R A) : TridendriformAlgebra R A :=
  TridendriformAlgebra.ofIsTridendriformTriple D.prec D.succ 0
    D.isDendriformPair.isTridendriformTriple_zero_dot

theorem toTridendriformAlgebra_def (D : DendriformAlgebra R A) :
    D.toTridendriformAlgebra = TridendriformAlgebra.ofIsTridendriformTriple D.prec D.succ 0
      D.isDendriformPair.isTridendriformTriple_zero_dot := rfl

@[simp, grind =] theorem toTridendriformAlgebra_prec_apply (D : DendriformAlgebra R A) (x y : A) :
    D.toTridendriformAlgebra.prec x y = D.prec x y := rfl

@[simp, grind =] theorem toTridendriformAlgebra_succ_apply (D : DendriformAlgebra R A) (x y : A) :
    D.toTridendriformAlgebra.succ x y = D.succ x y := rfl

@[simp, grind =] theorem toTridendriformAlgebra_dot_apply (D : DendriformAlgebra R A) (x y : A) :
    D.toTridendriformAlgebra.dot x y = 0 := rfl

@[simp, grind =] theorem toTridendriformAlgebra_toLeftDendriform (D : DendriformAlgebra R A) :
    D.toTridendriformAlgebra.toLeftDendriform = D :=
  DendriformAlgebra.ext (fun x y ↦ add_zero (D.prec x y)) fun _ _ ↦ rfl

@[simp, grind =] theorem toTridendriformAlgebra_toRightDendriform (D : DendriformAlgebra R A) :
    D.toTridendriformAlgebra.toRightDendriform = D :=
  DendriformAlgebra.ext (fun _ _ ↦ rfl) fun x y ↦ add_zero (D.succ x y)

end DendriformAlgebra

end TridendriformSemiring

/-! ### 5. `[Nontrivial]` positive and negative witnesses -/

namespace DualNumber

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The Zinbiel binary operation $(a_1 + b_1 \varepsilon) \prec (a_2 + b_2 \varepsilon) =
(a_1 a_2) \varepsilon$ on `DualNumber R`, induced by the weight-zero Rota–Baxter derivation inverse
$a + b \varepsilon \mapsto a \varepsilon$ on $R[\varepsilon]$. -/
def zinbielPrec : DualNumber R →ₗ[R] DualNumber R →ₗ[R] DualNumber R :=
  LinearMap.mk₂ R (fun x y ↦ TrivSqZeroExt.inr (x.fst * y.fst))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem zinbielPrec_def :
    zinbielPrec R =
      LinearMap.mk₂ R (fun x y ↦ TrivSqZeroExt.inr (x.fst * y.fst))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) := rfl

@[simp, grind =] theorem zinbielPrec_apply (x y : DualNumber R) :
    zinbielPrec R x y = TrivSqZeroExt.inr (x.fst * y.fst) := rfl

/-- `DualNumber.zinbielPrec R` satisfies the Zinbiel identity over any commutative semiring $R$. -/
theorem isZinbielOp_zinbielPrec : IsZinbielOp (zinbielPrec R) := by
  intro x y z
  apply TrivSqZeroExt.ext
  · rfl
  · change 0 * z.fst = x.fst * (0 + 0)
    rw [zero_mul, add_zero, mul_zero]

/-- Nontrivial Zinbiel algebra structure on `DualNumber R`. -/
def zinbielAlgebra : ZinbielAlgebra R (DualNumber R) :=
  ZinbielAlgebra.ofIsZinbielOp (zinbielPrec R) (isZinbielOp_zinbielPrec R)

theorem zinbielAlgebra_def :
    zinbielAlgebra R =
      ZinbielAlgebra.ofIsZinbielOp (zinbielPrec R) (isZinbielOp_zinbielPrec R) := rfl

@[grind =] theorem zinbielAlgebra_prec_apply (x y : DualNumber R) :
    (zinbielAlgebra R).prec x y = TrivSqZeroExt.inr (x.fst * y.fst) := rfl

/-- Symmetric dendriform algebra on `DualNumber R` induced by `DualNumber.zinbielAlgebra`. -/
def dendriformAlgebra : DendriformAlgebra R (DualNumber R) := (zinbielAlgebra R).toDendriformAlgebra

theorem dendriformAlgebra_def : dendriformAlgebra R = (zinbielAlgebra R).toDendriformAlgebra := rfl

@[grind =] theorem dendriformAlgebra_prec_apply (x y : DualNumber R) :
    (dendriformAlgebra R).prec x y = TrivSqZeroExt.inr (x.fst * y.fst) := rfl

@[grind =] theorem dendriformAlgebra_succ_apply (x y : DualNumber R) :
    (dendriformAlgebra R).succ x y = TrivSqZeroExt.inr (y.fst * x.fst) := rfl

/-- Tridendriform algebra structure on `DualNumber R` induced by `DualNumber.dendriformAlgebra`. -/
def tridendriformAlgebra : TridendriformAlgebra R (DualNumber R) :=
  (dendriformAlgebra R).toTridendriformAlgebra

theorem tridendriformAlgebra_def :
    tridendriformAlgebra R = (dendriformAlgebra R).toTridendriformAlgebra := rfl

/-- Over a nontrivial commutative semiring $R$, `DualNumber.zinbielPrec R` is nonzero (evaluating
to $\varepsilon \neq 0$ at $(1, 1)$). -/
theorem zinbielPrec_ne_zero [Nontrivial R] : zinbielPrec R ≠ 0 := by
  intro h
  have h1 : (zinbielPrec R 1 1).snd = ((0 : DualNumber R →ₗ[R] DualNumber R →ₗ[R] DualNumber R)
      1 1).snd :=
    congrArg (fun f ↦ (f 1 1).snd) h
  simp only [zinbielPrec_apply, TrivSqZeroExt.fst_one, mul_one, TrivSqZeroExt.snd_inr,
    LinearMap.zero_apply, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative semiring $R$, `DualNumber R` carries a nonzero Zinbiel algebra
structure. -/
theorem exists_nontrivial_zinbielAlgebra [Nontrivial R] :
    ∃ Z : ZinbielAlgebra R (DualNumber R), Z.prec ≠ 0 :=
  ⟨zinbielAlgebra R, zinbielPrec_ne_zero R⟩

/-- Over a nontrivial commutative semiring $R$, `DualNumber R` carries a nonzero symmetric
dendriform algebra structure. -/
theorem exists_nontrivial_symmetric_dendriformAlgebra [Nontrivial R] :
    ∃ D : DendriformAlgebra R (DualNumber R), D.prec ≠ 0 ∧ D.IsSymmetric :=
  ⟨dendriformAlgebra R, zinbielPrec_ne_zero R, (zinbielAlgebra R).isSymmetric_toDendriformAlgebra⟩

/-- Over a nontrivial commutative semiring $R$, `DualNumber R` carries a nonzero tridendriform
algebra structure. -/
theorem exists_nontrivial_tridendriformAlgebra [Nontrivial R] :
    ∃ T : TridendriformAlgebra R (DualNumber R), T.prec ≠ 0 :=
  ⟨tridendriformAlgebra R, zinbielPrec_ne_zero R⟩

end CommSemiring

end DualNumber

namespace Prod

section CommRing

variable (R : Type*) [CommRing R]

/-- Over any nontrivial commutative ring $R$, `Prod.fstProjDendriformAlgebra R` is not symmetric. -/
theorem not_isSymmetric_fstProjDendriformAlgebra [Nontrivial R] :
    ¬ (fstProjDendriformAlgebra R).IsSymmetric := by
  intro h
  have h1 := congrArg Prod.fst (h (1, 0) (1, 0))
  rw [fstProjDendriformAlgebra_succ_apply, fstProjDendriformAlgebra_prec_apply, mul_one] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring $R$, $R × R$ carries a non-symmetric dendriform
algebra structure. -/
theorem exists_not_isSymmetric_dendriformAlgebra [Nontrivial R] :
    ∃ D : DendriformAlgebra R (R × R), ¬ D.IsSymmetric :=
  ⟨fstProjDendriformAlgebra R, not_isSymmetric_fstProjDendriformAlgebra R⟩

end CommRing

end Prod

section IntCounterexamples

/-- Standard integer multiplication `LinearMap.mul ℤ ℤ` does not satisfy the Zinbiel identity
($1 \neq 2$ at $(1, 1, 1)$). -/
theorem not_isZinbielOp_int_mul : ¬ IsZinbielOp (LinearMap.mul ℤ ℤ) := by
  intro h
  have h1 := h 1 1 1
  simp only [LinearMap.mul_apply'] at h1
  omega

/-- The triple `(LinearMap.mul ℤ ℤ, LinearMap.mul ℤ ℤ, LinearMap.mul ℤ ℤ)` is not a tridendriform
triple on `ℤ`. -/
theorem not_isTridendriformTriple_int_mul :
    ¬ IsTridendriformTriple (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) := by
  intro h
  have h1 := h.1 1 1 1
  simp only [LinearMap.mul_apply'] at h1
  omega

/-- Scaling by $2$ on `DualNumber ℤ` is linear and nonzero, but fails `IsZinbielHom` for
`DualNumber.zinbielAlgebra ℤ` ($2 \varepsilon \neq 4 \varepsilon$ at $(1, 1)$). -/
theorem not_isZinbielHom_two_smul_id_dualNumber :
    ¬ IsZinbielHom
      (DualNumber.zinbielAlgebra ℤ).prec (DualNumber.zinbielAlgebra ℤ).prec
      ((2 : ℤ) • (LinearMap.id : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)) := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd (h 1 1)
  change (2 : ℤ) * 1 = (1 + 1) * (1 + 1) at hs
  omega

/-- Non-vacuous nonzero Zinbiel endomorphism witness on `DualNumber ℤ` together with a negative
non-homomorphism witness on the same nontrivial carrier. -/
theorem exists_zinbielHom_and_not_isZinbielHom_dualNumber :
    (∃ f : ZinbielHom (DualNumber.zinbielAlgebra ℤ) (DualNumber.zinbielAlgebra ℤ),
      (f : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ) ≠ 0) ∧
    ∃ g : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ,
      ¬ IsZinbielHom
        (DualNumber.zinbielAlgebra ℤ).prec (DualNumber.zinbielAlgebra ℤ).prec g :=
  ⟨⟨ZinbielHom.id (DualNumber.zinbielAlgebra ℤ), fun h ↦
      one_ne_zero (α := ℤ) (congrArg (fun φ : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ ↦ (φ 1).fst) h)⟩,
    (2 : ℤ) • LinearMap.id, not_isZinbielHom_two_smul_id_dualNumber⟩

/-- Scaling by $2$ on `DualNumber ℤ` is linear and nonzero, but fails `IsDendriformHom` for
`DualNumber.dendriformAlgebra ℤ` ($2 \varepsilon \neq 4 \varepsilon$ at $(1, 1)$). -/
theorem not_isDendriformHom_two_smul_id_dualNumber :
    ¬ IsDendriformHom
      (DualNumber.dendriformAlgebra ℤ).prec (DualNumber.dendriformAlgebra ℤ).succ
      (DualNumber.dendriformAlgebra ℤ).prec (DualNumber.dendriformAlgebra ℤ).succ
      ((2 : ℤ) • (LinearMap.id : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)) := by
  rw [DualNumber.dendriformAlgebra_def, ZinbielAlgebra.isDendriformHom_toDendriformAlgebra_iff]
  exact not_isZinbielHom_two_smul_id_dualNumber

/-- Non-vacuous nonzero dendriform endomorphism witness on `DualNumber ℤ` together with a negative
non-homomorphism witness on the same nontrivial carrier. -/
theorem exists_dendriformHom_and_not_isDendriformHom_dualNumber :
    (∃ f : DendriformHom (DualNumber.dendriformAlgebra ℤ) (DualNumber.dendriformAlgebra ℤ),
      (f : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ) ≠ 0) ∧
    ∃ g : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ,
      ¬ IsDendriformHom
        (DualNumber.dendriformAlgebra ℤ).prec (DualNumber.dendriformAlgebra ℤ).succ
        (DualNumber.dendriformAlgebra ℤ).prec (DualNumber.dendriformAlgebra ℤ).succ g :=
  ⟨⟨DendriformHom.id (DualNumber.dendriformAlgebra ℤ), fun h ↦
      one_ne_zero (α := ℤ) (congrArg (fun φ : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ ↦ (φ 1).fst) h)⟩,
    (2 : ℤ) • LinearMap.id, not_isDendriformHom_two_smul_id_dualNumber⟩

end IntCounterexamples
