module

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# Perm Algebras and Right-Symmetric Associativity

This module develops Chapoton's Perm algebras over commutative semirings, including the unbundled
`RotaBaxter.IsPermOp` predicate, the bundled `RotaBaxter.PermAlgebra` carrier, right-commutativity
of left-iterated products $(x \ast y) \ast z = (x \ast z) \ast y$, scalar actions, canonical
realizations from non-unital commutative associative algebras, bridges to the canonical
`LinearMap.IsPermMul`, `PermRing`, and `PermAlgebra` typeclasses over commutative rings, unbundled
and bundled Perm homomorphisms (`RotaBaxter.IsPermHom`, `RotaBaxter.PermHom`), a genuine
non-commutative Perm realization on $R \times R$, and an associative non-Perm counterexample on
$\mathbb{Z} \times \mathbb{Z}$, all under standard Lean axioms.

## Main declarations

- `RotaBaxter.IsPermOp`, `RotaBaxter.PermAlgebra`, `RotaBaxter.PermAlgebra.star_star_right_comm`,
  `RotaBaxter.PermAlgebra.ofIsPermOp`, `RotaBaxter.PermAlgebra.ofCommSemiring`,
  `RotaBaxter.isPermOp_iff_isPermMul`, `RotaBaxter.PermAlgebra.toPermRing`,
  `RotaBaxter.PermAlgebra.toPermAlgebra`, `RotaBaxter.PermAlgebra.ofPermAlgebra`: Perm operations,
  bundled Perm algebras over a commutative semiring, left-iterated right-commutativity,
  forgetful construction from non-unital commutative semirings, and bridges with `PermRing`,
  `PermAlgebra`, and `LinearMap.IsPermMul`.
- `RotaBaxter.IsPermHom`, `RotaBaxter.PermHom`, `RotaBaxter.PermHom.id`, `RotaBaxter.PermHom.comp`:
  unbundled and bundled $R$-linear homomorphisms of Perm algebras equipped with `FunLike`,
  `LinearMapClass`, identity, and composition.
- `Prod.rightPermMul`, `Prod.rightPermAlgebra`, `Prod.rightPermAlgebra_star_not_comm`,
  `Prod.leftMul`, `Prod.leftMul_assoc`, `RotaBaxter.not_isPermOp_prod_leftMul`,
  `RotaBaxter.not_isPermHom_two_smul_id_prod`: nontrivial non-commutative Perm algebra on $R \times
  R$ and associative non-Perm and non-morphism counterexamples on $\mathbb{Z} \times \mathbb{Z}$.

## References

* Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*,
  arXiv:2512.19322 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Perm operations, Perm algebras, and morphisms -/

namespace RotaBaxter

section PermSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

/-- An $R$-bilinear operation `star` ($\ast$) on an $R$-module $A$ over a commutative semiring $R$
is a Perm operation if it is associative, $(x \ast y) \ast z = x \ast (y \ast z)$, and
right-commutative after a single left factor, $x \ast (y \ast z) = x \ast (z \ast y)$, for all
$x, y, z \in A$. -/
def IsPermOp (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, star (star x y) z = star x (star y z)) ∧
    (∀ x y z : A, star x (star y z) = star x (star z y))

theorem isPermOp_def (star : A →ₗ[R] A →ₗ[R] A) :
    IsPermOp star =
      ((∀ x y z : A, star (star x y) z = star x (star y z)) ∧
        (∀ x y z : A, star x (star y z) = star x (star z y))) := by
  rfl

/-- Definitional characterization of `RotaBaxter.IsPermOp`. -/
@[simp, grind =]
theorem isPermOp_iff {star : A →ₗ[R] A →ₗ[R] A} :
    IsPermOp star ↔
      (∀ x y z : A, star (star x y) z = star x (star y z)) ∧
        (∀ x y z : A, star x (star y z) = star x (star z y)) := by
  rfl

/-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$ for a Perm operation. -/
theorem IsPermOp.star_star {star : A →ₗ[R] A →ₗ[R] A} (h : IsPermOp star) (x y z : A) :
    star (star x y) z = star x (star y z) :=
  h.1 x y z

/-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$ for a Perm operation. -/
theorem IsPermOp.star_right_comm {star : A →ₗ[R] A →ₗ[R] A} (h : IsPermOp star) (x y z : A) :
    star x (star y z) = star x (star z y) :=
  h.2 x y z

/-- The zero $R$-bilinear operation is a Perm operation. -/
theorem isPermOp_zero : IsPermOp (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Scaling a Perm operation by $r \in R$ preserves `RotaBaxter.IsPermOp`. -/
theorem IsPermOp.smul {star : A →ₗ[R] A →ₗ[R] A} (h : IsPermOp star) (r : R) :
    IsPermOp (r • star) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, h.1 x y z]
  · simp only [LinearMap.smul_apply, map_smul, h.2 x y z]

/-- Left-iterated right-commutativity $(x \ast y) \ast z = (x \ast z) \ast y$ for any Perm
operation. -/
theorem IsPermOp.star_star_right_comm {star : A →ₗ[R] A →ₗ[R] A} (h : IsPermOp star)
    (x y z : A) :
    star (star x y) z = star (star x z) y := by
  rw [h.1 x y z, h.2 x y z, ← h.1 x z y]

variable (R A) in
/-- Chapoton's Perm algebra structure on an $R$-module $A$ over a commutative semiring $R$,
consisting of an $R$-bilinear operation `star` ($\ast$) satisfying associativity
$(x \ast y) \ast z = x \ast (y \ast z)$ and right-commutativity
$x \ast (y \ast z) = x \ast (z \ast y)$. -/
structure PermAlgebra where
  /-- The Perm binary operation $\ast : A \to_R A \to_R A$. -/
  star : A →ₗ[R] A →ₗ[R] A
  /-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$. -/
  star_star' : ∀ x y z : A, star (star x y) z = star x (star y z)
  /-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$. -/
  star_right_comm' : ∀ x y z : A, star x (star y z) = star x (star z y)

namespace PermAlgebra

/-- Two Perm algebra structures on $A$ are equal if their `star` operations agree pointwise. -/
@[ext]
theorem ext {P₁ P₂ : PermAlgebra R A} (h : ∀ x y : A, P₁.star x y = P₂.star x y) : P₁ = P₂ := by
  rcases P₁ with ⟨s₁, _, _⟩
  rcases P₂ with ⟨s₂, _, _⟩
  obtain rfl : s₁ = s₂ := LinearMap.ext₂ h
  rfl

/-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$ in a Perm algebra. -/
theorem star_star (P : PermAlgebra R A) (x y z : A) :
    P.star (P.star x y) z = P.star x (P.star y z) :=
  P.star_star' x y z

/-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$ in a Perm algebra. -/
theorem star_right_comm (P : PermAlgebra R A) (x y z : A) :
    P.star x (P.star y z) = P.star x (P.star z y) :=
  P.star_right_comm' x y z

/-- Left-iterated right-commutativity $(x \ast y) \ast z = (x \ast z) \ast y$ in a Perm
algebra. -/
theorem star_star_right_comm (P : PermAlgebra R A) (x y z : A) :
    P.star (P.star x y) z = P.star (P.star x z) y := by
  rw [P.star_star x y z, P.star_right_comm x y z, ← P.star_star x z y]

/-- The underlying bilinear map of a `RotaBaxter.PermAlgebra` satisfies `RotaBaxter.IsPermOp`. -/
theorem isPermOp (P : PermAlgebra R A) : IsPermOp P.star :=
  ⟨P.star_star', P.star_right_comm'⟩

/-- Constructs a `RotaBaxter.PermAlgebra` from an $R$-bilinear map satisfying
`RotaBaxter.IsPermOp`. -/
def ofIsPermOp (star : A →ₗ[R] A →ₗ[R] A) (h : IsPermOp star) : PermAlgebra R A where
  star := star
  star_star' := h.star_star
  star_right_comm' := h.star_right_comm

theorem ofIsPermOp_def (star : A →ₗ[R] A →ₗ[R] A) (h : IsPermOp star) :
    ofIsPermOp star h = ⟨star, h.star_star, h.star_right_comm⟩ := by
  rfl

@[simp, grind =]
theorem ofIsPermOp_star (star : A →ₗ[R] A →ₗ[R] A) (h : IsPermOp star) :
    (ofIsPermOp star h).star = star := by
  rfl

@[grind =]
theorem ofIsPermOp_star_apply (star : A →ₗ[R] A →ₗ[R] A) (h : IsPermOp star) (x y : A) :
    (ofIsPermOp star h).star x y = star x y := by
  rfl

/-- Trivial Perm algebra structure on $A$ with $\ast = 0$. -/
instance instZero : Zero (PermAlgebra R A) :=
  ⟨ofIsPermOp 0 isPermOp_zero⟩

/-- Default inhabited instance on `RotaBaxter.PermAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (PermAlgebra R A) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_star : (0 : PermAlgebra R A).star = 0 := by
  rfl

@[grind =]
theorem zero_star_apply (x y : A) : (0 : PermAlgebra R A).star x y = 0 := by
  rfl

/-- Scalar action of $R$ on `RotaBaxter.PermAlgebra R A` scaling `star` by $r \in R$. -/
instance instMulAction : MulAction R (PermAlgebra R A) where
  smul r P := ofIsPermOp (r • P.star) (P.isPermOp.smul r)
  one_smul P := by exact ext fun x y ↦ one_smul R (P.star x y)
  mul_smul r s P := by exact ext fun x y ↦ mul_smul r s (P.star x y)

@[simp, grind =]
theorem smul_star (r : R) (P : PermAlgebra R A) :
    (r • P).star = r • P.star := by
  rfl

@[grind =]
theorem smul_star_apply (r : R) (P : PermAlgebra R A) (x y : A) :
    (r • P).star x y = r • P.star x y := by
  rfl

end PermAlgebra

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines two $R$-bilinear
operations `star₁` on $A$ and `star₂` on $B$, i.e., $f(x \ast_1 y) = f(x) \ast_2 f(y)$. -/
def IsPermHom (star₁ : A →ₗ[R] A →ₗ[R] A) (star₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  ∀ x y : A, f (star₁ x y) = star₂ (f x) (f y)

theorem isPermHom_def (star₁ : A →ₗ[R] A →ₗ[R] A) (star₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsPermHom star₁ star₂ f = ∀ x y : A, f (star₁ x y) = star₂ (f x) (f y) := by
  rfl

/-- Definitional characterization of `RotaBaxter.IsPermHom`. -/
@[simp, grind =]
theorem isPermHom_iff {star₁ : A →ₗ[R] A →ₗ[R] A} {star₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsPermHom star₁ star₂ f ↔ ∀ x y : A, f (star₁ x y) = star₂ (f x) (f y) := by
  rfl

/-- Applying an `RotaBaxter.IsPermHom` map to a `star₁` product. -/
theorem IsPermHom.map_star {star₁ : A →ₗ[R] A →ₗ[R] A} {star₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : IsPermHom star₁ star₂ f) (x y : A) :
    f (star₁ x y) = star₂ (f x) (f y) :=
  hf x y

/-- The zero $R$-linear map satisfies `RotaBaxter.IsPermHom` between any two $R$-bilinear
operations. -/
theorem isPermHom_zero (star₁ : A →ₗ[R] A →ₗ[R] A) (star₂ : B →ₗ[R] B →ₗ[R] B) :
    IsPermHom star₁ star₂ (0 : A →ₗ[R] B) :=
  fun _ _ ↦ (star₂.map_zero₂ 0).symm

/-- The identity $R$-linear map satisfies `RotaBaxter.IsPermHom` for any $R$-bilinear operation. -/
theorem isPermHom_id (star : A →ₗ[R] A →ₗ[R] A) :
    IsPermHom star star (LinearMap.id : A →ₗ[R] A) :=
  fun _ _ ↦ rfl

/-- Composition of $R$-linear maps preserves `RotaBaxter.IsPermHom`. -/
theorem IsPermHom.comp {star₁ : A →ₗ[R] A →ₗ[R] A} {star₂ : B →ₗ[R] B →ₗ[R] B}
    {star₃ : C →ₗ[R] C →ₗ[R] C} {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsPermHom star₂ star₃ g) (hf : IsPermHom star₁ star₂ f) :
    IsPermHom star₁ star₃ (g.comp f) :=
  fun x y ↦ by rw [LinearMap.comp_apply, hf x y, hg (f x) (f y)]; rfl

/-- Bundled $R$-linear homomorphism between Perm algebras $P_1$ on $A$ and $P_2$ on $B$,
preserving the Perm operation `star`. -/
structure PermHom (P₁ : PermAlgebra R A) (P₂ : PermAlgebra R B)
    extends A →ₗ[R] B where
  /-- Compatibility with the Perm operation $\ast$. -/
  map_star' : ∀ x y : A, toFun (P₁.star x y) = P₂.star (toFun x) (toFun y)

namespace PermHom

variable {P₁ : PermAlgebra R A} {P₂ : PermAlgebra R B} {P₃ : PermAlgebra R C}

attribute [coe] PermHom.toLinearMap

/-- Function-like coercion from `RotaBaxter.PermHom P₁ P₂` to functions $A \to B$. -/
instance instFunLike : FunLike (PermHom P₁ P₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _⟩
    rcases g with ⟨gₗ, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

/-- $R$-linear map class instance on `RotaBaxter.PermHom P₁ P₂`. -/
instance instLinearMapClass : LinearMapClass (PermHom P₁ P₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `RotaBaxter.PermHom P₁ P₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (PermHom P₁ P₂) (A →ₗ[R] B) where
  coe := PermHom.toLinearMap

/-- Two Perm homomorphisms are equal if they agree at every element of $A$. -/
@[ext]
theorem ext {f g : PermHom P₁ P₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, norm_cast]
theorem coe_toLinearMap (f : PermHom P₁ P₂) : ⇑f.toLinearMap = f := by
  rfl

theorem toLinearMap_apply (f : PermHom P₁ P₂) (x : A) : f.toLinearMap x = f x := by
  rfl

@[simp, grind =]
theorem mk_apply (f : A →ₗ[R] B)
    (hstar : ∀ x y : A, f (P₁.star x y) = P₂.star (f x) (f y)) (x : A) :
    (PermHom.mk f hstar) x = f x := by
  rfl

@[simp, grind =]
theorem map_star (f : PermHom P₁ P₂) (x y : A) :
    f (P₁.star x y) = P₂.star (f x) (f y) :=
  f.map_star' x y

/-- The underlying $R$-linear map of a `RotaBaxter.PermHom` satisfies `RotaBaxter.IsPermHom`. -/
theorem isPermHom (f : PermHom P₁ P₂) :
    IsPermHom P₁.star P₂.star f.toLinearMap :=
  f.map_star

/-- Bundles an $R$-linear map satisfying `RotaBaxter.IsPermHom` as a `RotaBaxter.PermHom`. -/
def ofIsPermHom (f : A →ₗ[R] B) (hf : IsPermHom P₁.star P₂.star f) : PermHom P₁ P₂ :=
  ⟨f, hf.map_star⟩

theorem ofIsPermHom_def (f : A →ₗ[R] B) (hf : IsPermHom P₁.star P₂.star f) :
    ofIsPermHom (P₁ := P₁) (P₂ := P₂) f hf = ⟨f, hf.map_star⟩ := by
  rfl

@[simp, grind =]
theorem ofIsPermHom_apply (f : A →ₗ[R] B) (hf : IsPermHom P₁.star P₂.star f) (x : A) :
    ofIsPermHom (P₁ := P₁) (P₂ := P₂) f hf x = f x := by
  rfl

@[simp, grind =]
theorem toLinearMap_ofIsPermHom (f : A →ₗ[R] B) (hf : IsPermHom P₁.star P₂.star f) :
    (ofIsPermHom (P₁ := P₁) (P₂ := P₂) f hf).toLinearMap = f := by
  rfl

/-- Zero Perm homomorphism sending every element to $0$. -/
instance instZero : Zero (PermHom P₁ P₂) :=
  ⟨ofIsPermHom 0 (isPermHom_zero P₁.star P₂.star)⟩

/-- Default inhabited instance on `RotaBaxter.PermHom P₁ P₂` given by the zero morphism. -/
instance instInhabited : Inhabited (PermHom P₁ P₂) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply (x : A) : (0 : PermHom P₁ P₂) x = 0 := by
  rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : PermHom P₁ P₂).toLinearMap = 0 := by
  rfl

variable (P₁) in
/-- Identity Perm homomorphism on $P_1$. -/
def id : PermHom P₁ P₁ :=
  ofIsPermHom LinearMap.id (isPermHom_id P₁.star)

theorem id_def : id P₁ = ofIsPermHom LinearMap.id (isPermHom_id P₁.star) := by
  rfl

@[simp, grind =]
theorem id_apply (x : A) : id P₁ x = x := by
  rfl

@[simp, grind =]
theorem toLinearMap_id : (id P₁).toLinearMap = LinearMap.id := by
  rfl

/-- Composition of Perm homomorphisms. -/
def comp (g : PermHom P₂ P₃) (f : PermHom P₁ P₂) : PermHom P₁ P₃ :=
  ofIsPermHom (g.toLinearMap.comp f.toLinearMap) (g.isPermHom.comp f.isPermHom)

theorem comp_def (g : PermHom P₂ P₃) (f : PermHom P₁ P₂) :
    g.comp f =
      ofIsPermHom (g.toLinearMap.comp f.toLinearMap) (g.isPermHom.comp f.isPermHom) := by
  rfl

@[simp, grind =]
theorem comp_apply (g : PermHom P₂ P₃) (f : PermHom P₁ P₂) (x : A) :
    g.comp f x = g (f x) := by
  rfl

@[simp, grind =]
theorem toLinearMap_comp (g : PermHom P₂ P₃) (f : PermHom P₁ P₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  rfl

/-- Associativity of composition of Perm homomorphisms. -/
theorem comp_assoc {E : Type*} [AddCommMonoid E] [Module R E] {P₄ : PermAlgebra R E}
    (h : PermHom P₃ P₄) (g : PermHom P₂ P₃) (f : PermHom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun x ↦ by simp only [comp_apply]

@[simp, grind =]
theorem id_comp (f : PermHom P₁ P₂) : (id P₂).comp f = f :=
  ext fun x ↦ by simp only [comp_apply, id_apply]

@[simp, grind =]
theorem comp_id (f : PermHom P₁ P₂) : f.comp (id P₁) = f :=
  ext fun x ↦ by simp only [comp_apply, id_apply]

end PermHom

end PermSemiring

section PermCommSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

variable (R A) in
/-- Multiplication on any non-unital commutative semiring with $R$-bilinear scalar compatibility is
a Perm operation. -/
theorem isPermOp_mul : IsPermOp (LinearMap.mul R A) :=
  ⟨fun x y z ↦ mul_assoc x y z, fun x y z ↦ congrArg (x * ·) (mul_comm y z)⟩

namespace PermAlgebra

variable (R A) in
/-- Canonical Perm algebra structure on any non-unital commutative semiring $A$ with $R$-bilinear
multiplication, setting `star := LinearMap.mul R A`. -/
def ofCommSemiring : PermAlgebra R A :=
  ofIsPermOp (LinearMap.mul R A) (isPermOp_mul R A)

variable (R A) in
theorem ofCommSemiring_def :
    ofCommSemiring R A = ofIsPermOp (LinearMap.mul R A) (isPermOp_mul R A) := by
  rfl

variable (R A) in
@[simp, grind =]
theorem ofCommSemiring_star :
    (ofCommSemiring R A).star = LinearMap.mul R A := by
  rfl

@[grind =]
theorem ofCommSemiring_star_apply (x y : A) :
    (ofCommSemiring R A).star x y = x * y := by
  rfl

end PermAlgebra

end PermCommSemiring

section PermRingBridge

/-- Over a commutative ring, `RotaBaxter.IsPermOp` coincides with `LinearMap.IsPermMul`. -/
theorem isPermOp_iff_isPermMul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {star : A →ₗ[R] A →ₗ[R] A} :
    IsPermOp star ↔ LinearMap.IsPermMul star := by
  simp only [isPermOp_iff, LinearMap.isPermMul_iff]

namespace PermAlgebra

/-- Equip the bilinear wrapper algebra `LinearMap.BilinAlg P.star` of a `RotaBaxter.PermAlgebra`
over a commutative ring with the canonical `PermRing` structure. -/
@[expose, instance_reducible]
def toPermRing {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (P : PermAlgebra R A) : PermRing (LinearMap.BilinAlg P.star) :=
  (isPermOp_iff_isPermMul.mp P.isPermOp).toPermRing

/-- Equip `LinearMap.BilinAlg P.star` with the canonical `_root_.PermAlgebra` structure. -/
@[expose, instance_reducible]
def toPermAlgebra {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (P : PermAlgebra R A) : @_root_.PermAlgebra R (LinearMap.BilinAlg P.star) _ P.toPermRing :=
  (isPermOp_iff_isPermMul.mp P.isPermOp).toPermAlgebra

/-- View any typeclass perm algebra `(R, A)` as a bundled `RotaBaxter.PermAlgebra R A`. -/
def ofPermAlgebra (R A : Type*) [CommRing R] [PermRing A] [_root_.PermAlgebra R A] :
    PermAlgebra R A :=
  ofIsPermOp (_root_.PermAlgebra.mul R A)
    (isPermOp_iff_isPermMul.mpr (_root_.PermAlgebra.isPermMul_mul (R := R) (A := A)))

@[simp, grind =]
theorem ofPermAlgebra_star (R A : Type*) [CommRing R] [PermRing A] [_root_.PermAlgebra R A] :
    (ofPermAlgebra R A).star = _root_.PermAlgebra.mul R A := by
  rfl

@[grind =]
theorem ofPermAlgebra_star_apply {R A : Type*} [CommRing R] [PermRing A] [_root_.PermAlgebra R A]
    (x y : A) : (ofPermAlgebra R A).star x y = x * y := by
  simp only [ofPermAlgebra_star, _root_.PermAlgebra.mul_apply]

end PermAlgebra

end PermRingBridge

end RotaBaxter

/-! ### 2. `[Nontrivial]` positive and negative witnesses on product modules -/

namespace Prod

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The $R$-bilinear right-projection product $(a_1, b_1) \ast_{\mathrm{R}} (a_2, b_2) =
(a_1 a_2, b_1 a_2)$ on $R \times R$. -/
def rightPermMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.2 * y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem rightPermMul_def :
    rightPermMul R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.2 * y.1))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) := by
  rfl

@[simp, grind =]
theorem rightPermMul_apply (x y : R × R) :
    rightPermMul R x y = (x.1 * y.1, x.2 * y.1) := by
  rfl

/-- `Prod.rightPermMul R` satisfies the Perm algebra axioms over any commutative semiring $R$. -/
theorem isPermOp_rightPermMul : RotaBaxter.IsPermOp (rightPermMul R) := by
  rw [RotaBaxter.isPermOp_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [rightPermMul_apply]
    exact Prod.ext (mul_assoc x.1 y.1 z.1) (mul_assoc x.2 y.1 z.1)
  · simp only [rightPermMul_apply]
    exact Prod.ext (congrArg (x.1 * ·) (mul_comm y.1 z.1))
      (congrArg (x.2 * ·) (mul_comm y.1 z.1))

/-- Non-commutative Perm algebra structure on $R \times R$ with
$(a_1, b_1) \ast (a_2, b_2) = (a_1 a_2, b_1 a_2)$. -/
def rightPermAlgebra : RotaBaxter.PermAlgebra R (R × R) :=
  RotaBaxter.PermAlgebra.ofIsPermOp (rightPermMul R) (isPermOp_rightPermMul R)

theorem rightPermAlgebra_def :
    rightPermAlgebra R =
      RotaBaxter.PermAlgebra.ofIsPermOp (rightPermMul R) (isPermOp_rightPermMul R) := by
  rfl

@[simp, grind =]
theorem rightPermAlgebra_star :
    (rightPermAlgebra R).star = rightPermMul R := by
  rfl

@[grind =]
theorem rightPermAlgebra_star_apply (x y : R × R) :
    (rightPermAlgebra R).star x y = (x.1 * y.1, x.2 * y.1) := by
  rfl

/-- Over any nontrivial commutative semiring $R$, `Prod.rightPermAlgebra R` is genuinely
non-commutative: $(0, 1) \ast (1, 0) = (0, 1) \neq (0, 0) = (1, 0) \ast (0, 1)$. -/
theorem rightPermAlgebra_star_not_comm [Nontrivial R] :
    (rightPermAlgebra R).star (0, 1) (1, 0) ≠ (rightPermAlgebra R).star (1, 0) (0, 1) := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [rightPermAlgebra_star_apply, mul_one, mul_zero] at h2
  exact one_ne_zero h2

/-- Over any nontrivial commutative semiring $R$, $R \times R$ carries a Perm algebra structure
whose operation is non-commutative. -/
theorem exists_noncomm_permAlgebra [Nontrivial R] :
    ∃ P : RotaBaxter.PermAlgebra R (R × R), ∃ x y : R × R, P.star x y ≠ P.star y x :=
  ⟨rightPermAlgebra R, (0, 1), (1, 0), rightPermAlgebra_star_not_comm R⟩

/-- The $R$-bilinear left-projection product $(a_1, b_1) \ast_{\mathrm{L}} (a_2, b_2) =
(a_1 a_2, a_1 b_2)$ on $R \times R$, which is associative yet fails right-commutativity when $R$ is
nontrivial. -/
def leftMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.1 * y.2))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem leftMul_def :
    leftMul R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.1 * y.2))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) := by
  rfl

@[simp, grind =]
theorem leftMul_apply (x y : R × R) :
    leftMul R x y = (x.1 * y.1, x.1 * y.2) := by
  rfl

/-- Associativity of `Prod.leftMul R`:
$((x \ast_{\mathrm{L}} y) \ast_{\mathrm{L}} z) = (x \ast_{\mathrm{L}} (y \ast_{\mathrm{L}} z))$. -/
theorem leftMul_assoc (x y z : R × R) :
    leftMul R (leftMul R x y) z = leftMul R x (leftMul R y z) := by
  simp only [leftMul_apply]
  exact Prod.ext (mul_assoc x.1 y.1 z.1) (mul_assoc x.1 y.1 z.2)

end CommSemiring

end Prod

namespace RotaBaxter

section IntPermCounterexamples

/-- On $\mathbb{Z} \times \mathbb{Z}$, the associative bilinear map `Prod.leftMul ℤ` sending
$(a_1, b_1), (a_2, b_2) \mapsto (a_1 a_2, a_1 b_2)$ fails `RotaBaxter.IsPermOp` at
$((1, 0), (0, 1), (1, 0))$. -/
theorem not_isPermOp_prod_leftMul : ¬ IsPermOp (Prod.leftMul ℤ) := by
  intro h
  have h2 := congrArg Prod.snd (h.star_right_comm (1, 0) (0, 1) (1, 0))
  simp only [Prod.leftMul_apply, mul_zero, one_mul] at h2
  omega

/-- Scaling by $2$ on $\mathbb{Z} \times \mathbb{Z}$ fails `RotaBaxter.IsPermHom` for
`Prod.rightPermAlgebra ℤ` ($2 \neq 4$ at $((1, 0), (1, 0))$). -/
theorem not_isPermHom_two_smul_id_prod :
    ¬ IsPermHom (Prod.rightPermAlgebra ℤ).star (Prod.rightPermAlgebra ℤ).star
      ((2 : ℤ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))) := by
  intro h
  have h1 := congrArg Prod.fst (h.map_star (1, 0) (1, 0))
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, Prod.rightPermAlgebra_star,
    Prod.rightPermMul_apply, mul_one, Prod.smul_fst, smul_eq_mul] at h1
  omega

end IntPermCounterexamples

end RotaBaxter
