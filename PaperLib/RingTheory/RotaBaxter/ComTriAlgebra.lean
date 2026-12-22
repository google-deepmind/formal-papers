module

public import PaperLib.RingTheory.RotaBaxter.PermAlgebra

/-!
# Commutative Triassociative Algebras (`ComTriAs`)

This module develops Loday–Vallette commutative triassociative algebras (`ComTriAs`) over
commutative semirings, including the unbundled `RotaBaxter.IsComTriPair` predicate, the bundled
`RotaBaxter.ComTriAlgebra` carrier, all derived cross-identities between $\ast$ and $\bullet$,
forgetful functors to `RotaBaxter.PermAlgebra`, diagonal realizations from non-unital commutative
semirings, unbundled and bundled `ComTriAs` homomorphisms (`RotaBaxter.IsComTriHom`,
`RotaBaxter.ComTriHom`), a genuine non-commutative realization on $R \times R$ with $\ast \neq
\bullet$, and negative counterexamples on $\mathbb{Z} \times \mathbb{Z}$, all under standard Lean
axioms.

## Main declarations

- `RotaBaxter.IsComTriPair`, `RotaBaxter.ComTriAlgebra`, `RotaBaxter.ComTriAlgebra.toPermAlgebra`,
  `RotaBaxter.ComTriAlgebra.ofIsComTriPair`, `RotaBaxter.ComTriAlgebra.ofCommSemiring`:
  commutative triassociative pairs and algebras over a commutative semiring, underlying Perm
  algebra, and diagonal commutative semiring realization.
- `RotaBaxter.ComTriAlgebra.star_star_right_comm`, `RotaBaxter.ComTriAlgebra.bullet_star_left`,
  `RotaBaxter.ComTriAlgebra.bullet_star_comm`, `RotaBaxter.ComTriAlgebra.bullet_left_comm`,
  `RotaBaxter.ComTriAlgebra.bullet_right_comm`: derived cross-identities for $(\ast, \bullet)$.
- `RotaBaxter.IsComTriHom`, `RotaBaxter.ComTriHom`, `RotaBaxter.ComTriHom.toPermHom`,
  `RotaBaxter.ComTriHom.id`, `RotaBaxter.ComTriHom.comp`: unbundled and bundled $R$-linear
  homomorphisms of commutative triassociative algebras.
- `Prod.fstMul`, `Prod.comTriAlgebra`, `Prod.comTriAlgebra_star_ne_bullet`,
  `Prod.comTriAlgebra_star_not_comm`, `RotaBaxter.not_isComTriPair_prod_leftMul`,
  `RotaBaxter.not_isComTriPair_prod_rightPermMul_zero`,
  `RotaBaxter.not_isComTriHom_two_smul_id_prod`: nontrivial positive realization on $R \times R$
  and negative counterexamples on $\mathbb{Z} \times \mathbb{Z}$.

## References

* Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*,
  arXiv:2512.19322 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Commutative triassociative pairs, algebras, derived cross-identities, and morphisms -/

namespace RotaBaxter

section ComTriSemiring

variable {R A B D : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid D] [Module R D]

/-- Two $R$-bilinear operations `star` ($\ast$) and `bullet` ($\bullet$) on an $R$-module $A$ over
a commutative semiring $R$ form a Loday–Vallette commutative triassociative pair if they satisfy:
1. $(x \ast y) \ast z = x \ast (y \ast z)$,
2. $x \ast (y \ast z) = x \ast (z \ast y)$,
3. $x \bullet y = y \bullet x$,
4. $(x \bullet y) \bullet z = x \bullet (y \bullet z)$,
5. $x \ast (y \bullet z) = x \ast (y \ast z)$,
6. $(x \bullet y) \ast z = x \bullet (y \ast z)$. -/
def IsComTriPair (star bullet : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, star (star x y) z = star x (star y z)) ∧
    (∀ x y z : A, star x (star y z) = star x (star z y)) ∧
    (∀ x y : A, bullet x y = bullet y x) ∧
    (∀ x y z : A, bullet (bullet x y) z = bullet x (bullet y z)) ∧
    (∀ x y z : A, star x (bullet y z) = star x (star y z)) ∧
    (∀ x y z : A, star (bullet x y) z = bullet x (star y z))

theorem isComTriPair_def (star bullet : A →ₗ[R] A →ₗ[R] A) :
    IsComTriPair star bullet =
      ((∀ x y z : A, star (star x y) z = star x (star y z)) ∧
        (∀ x y z : A, star x (star y z) = star x (star z y)) ∧
        (∀ x y : A, bullet x y = bullet y x) ∧
        (∀ x y z : A, bullet (bullet x y) z = bullet x (bullet y z)) ∧
        (∀ x y z : A, star x (bullet y z) = star x (star y z)) ∧
        (∀ x y z : A, star (bullet x y) z = bullet x (star y z))) := by
  rfl

/-- Definitional characterization of `RotaBaxter.IsComTriPair`. -/
theorem isComTriPair_iff {star bullet : A →ₗ[R] A →ₗ[R] A} :
    IsComTriPair star bullet ↔
      (∀ x y z : A, star (star x y) z = star x (star y z)) ∧
        (∀ x y z : A, star x (star y z) = star x (star z y)) ∧
        (∀ x y : A, bullet x y = bullet y x) ∧
        (∀ x y z : A, bullet (bullet x y) z = bullet x (bullet y z)) ∧
        (∀ x y z : A, star x (bullet y z) = star x (star y z)) ∧
        (∀ x y z : A, star (bullet x y) z = bullet x (star y z)) := by
  rfl

/-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$ for a commutative triassociative pair. -/
theorem IsComTriPair.star_star {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y z : A) :
    star (star x y) z = star x (star y z) :=
  h.1 x y z

/-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$ for a commutative triassociative
pair. -/
theorem IsComTriPair.star_right_comm {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y z : A) :
    star x (star y z) = star x (star z y) :=
  h.2.1 x y z

/-- Commutativity $x \bullet y = y \bullet x$ for a commutative triassociative pair. -/
theorem IsComTriPair.bullet_comm {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y : A) :
    bullet x y = bullet y x :=
  h.2.2.1 x y

/-- Associativity $(x \bullet y) \bullet z = x \bullet (y \bullet z)$ for a commutative
triassociative pair. -/
theorem IsComTriPair.bullet_assoc {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y z : A) :
    bullet (bullet x y) z = bullet x (bullet y z) :=
  h.2.2.2.1 x y z

/-- Right absorption $x \ast (y \bullet z) = x \ast (y \ast z)$ for a commutative triassociative
pair. -/
theorem IsComTriPair.star_bullet {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y z : A) :
    star x (bullet y z) = star x (star y z) :=
  h.2.2.2.2.1 x y z

/-- Mixed associativity $(x \bullet y) \ast z = x \bullet (y \ast z)$ for a commutative
triassociative pair. -/
theorem IsComTriPair.bullet_star {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (x y z : A) :
    star (bullet x y) z = bullet x (star y z) :=
  h.2.2.2.2.2 x y z

/-- The pair of zero $R$-bilinear operations forms a commutative triassociative pair. -/
theorem isComTriPair_zero :
    IsComTriPair (0 : A →ₗ[R] A →ₗ[R] A) 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Scaling both operations of a commutative triassociative pair by $r \in R$ preserves
`RotaBaxter.IsComTriPair`. -/
theorem IsComTriPair.smul {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) (r : R) :
    IsComTriPair (r • star) (r • bullet) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, h₁ x y z]
  · simp only [LinearMap.smul_apply, map_smul, h₂ x y z]
  · simp only [LinearMap.smul_apply, h₃ x y]
  · simp only [LinearMap.smul_apply, map_smul, h₄ x y z]
  · simp only [LinearMap.smul_apply, map_smul, h₅ x y z]
  · simp only [LinearMap.smul_apply, map_smul, h₆ x y z]

/-- The `star` operation of any commutative triassociative pair satisfies
`RotaBaxter.IsPermOp`. -/
theorem IsComTriPair.isPermOp {star bullet : A →ₗ[R] A →ₗ[R] A}
    (h : IsComTriPair star bullet) : IsPermOp star := by
  rw [isPermOp_iff]
  exact ⟨h.star_star, h.star_right_comm⟩

variable (R A) in
/-- Loday–Vallette commutative triassociative algebra (`ComTriAs`) structure on an $R$-module $A$
over a commutative semiring $R$, consisting of $R$-bilinear operations `star` ($\ast$) and
`bullet` ($\bullet$) satisfying the Perm axioms for $\ast$, commutativity and associativity for
$\bullet$, and the absorption/exchange laws $x \ast (y \bullet z) = x \ast (y \ast z)$ and
$(x \bullet y) \ast z = x \bullet (y \ast z)$. -/
structure ComTriAlgebra where
  /-- The Perm binary operation $\ast : A \to_R A \to_R A$. -/
  star : A →ₗ[R] A →ₗ[R] A
  /-- The commutative associative binary operation $\bullet : A \to_R A \to_R A$. -/
  bullet : A →ₗ[R] A →ₗ[R] A
  /-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$ of `star`. -/
  star_star' : ∀ x y z : A, star (star x y) z = star x (star y z)
  /-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$ of `star`. -/
  star_right_comm' : ∀ x y z : A, star x (star y z) = star x (star z y)
  /-- Commutativity $x \bullet y = y \bullet x$ of `bullet`. -/
  bullet_comm' : ∀ x y : A, bullet x y = bullet y x
  /-- Associativity $(x \bullet y) \bullet z = x \bullet (y \bullet z)$ of `bullet`. -/
  bullet_assoc' : ∀ x y z : A, bullet (bullet x y) z = bullet x (bullet y z)
  /-- Right absorption $x \ast (y \bullet z) = x \ast (y \ast z)$. -/
  star_bullet' : ∀ x y z : A, star x (bullet y z) = star x (star y z)
  /-- Mixed associativity $(x \bullet y) \ast z = x \bullet (y \ast z)$. -/
  bullet_star' : ∀ x y z : A, star (bullet x y) z = bullet x (star y z)

namespace ComTriAlgebra

/-- Two commutative triassociative algebra structures on $A$ are equal if their `star` and `bullet`
operations agree pointwise. -/
@[ext]
theorem ext {C₁ C₂ : ComTriAlgebra R A}
    (hstar : ∀ x y : A, C₁.star x y = C₂.star x y)
    (hbullet : ∀ x y : A, C₁.bullet x y = C₂.bullet x y) : C₁ = C₂ := by
  rcases C₁ with ⟨s₁, b₁, _, _, _, _, _, _⟩
  rcases C₂ with ⟨s₂, b₂, _, _, _, _, _, _⟩
  obtain rfl : s₁ = s₂ := LinearMap.ext₂ hstar
  obtain rfl : b₁ = b₂ := LinearMap.ext₂ hbullet
  rfl

/-- Associativity $(x \ast y) \ast z = x \ast (y \ast z)$ of `C.star`. -/
theorem star_star (C : ComTriAlgebra R A) (x y z : A) :
    C.star (C.star x y) z = C.star x (C.star y z) :=
  C.star_star' x y z

/-- Right-commutativity $x \ast (y \ast z) = x \ast (z \ast y)$ of `C.star`. -/
theorem star_right_comm (C : ComTriAlgebra R A) (x y z : A) :
    C.star x (C.star y z) = C.star x (C.star z y) :=
  C.star_right_comm' x y z

/-- Commutativity $x \bullet y = y \bullet x$ of `C.bullet`. -/
theorem bullet_comm (C : ComTriAlgebra R A) (x y : A) :
    C.bullet x y = C.bullet y x :=
  C.bullet_comm' x y

/-- Associativity $(x \bullet y) \bullet z = x \bullet (y \bullet z)$ of `C.bullet`. -/
theorem bullet_assoc (C : ComTriAlgebra R A) (x y z : A) :
    C.bullet (C.bullet x y) z = C.bullet x (C.bullet y z) :=
  C.bullet_assoc' x y z

/-- Right absorption $x \ast (y \bullet z) = x \ast (y \ast z)$. -/
theorem star_bullet (C : ComTriAlgebra R A) (x y z : A) :
    C.star x (C.bullet y z) = C.star x (C.star y z) :=
  C.star_bullet' x y z

/-- Mixed associativity $(x \bullet y) \ast z = x \bullet (y \ast z)$. -/
theorem bullet_star (C : ComTriAlgebra R A) (x y z : A) :
    C.star (C.bullet x y) z = C.bullet x (C.star y z) :=
  C.bullet_star' x y z

/-- Derived right-commutativity $(x \ast y) \ast z = (x \ast z) \ast y$ of left-iterated `star`
products. -/
theorem star_star_right_comm (C : ComTriAlgebra R A) (x y z : A) :
    C.star (C.star x y) z = C.star (C.star x z) y := by
  rw [C.star_star x y z, C.star_right_comm x y z, ← C.star_star x z y]

/-- Derived left exchange identity $(x \ast y) \bullet z = (x \bullet z) \ast y$. -/
theorem bullet_star_left (C : ComTriAlgebra R A) (x y z : A) :
    C.bullet (C.star x y) z = C.star (C.bullet x z) y := by
  rw [C.bullet_comm (C.star x y) z, ← C.bullet_star z x y, C.bullet_comm z x]

/-- Derived cross-commutativity identity $(x \ast y) \bullet z = x \bullet (z \ast y)$. -/
theorem bullet_star_comm (C : ComTriAlgebra R A) (x y z : A) :
    C.bullet (C.star x y) z = C.bullet x (C.star z y) := by
  rw [C.bullet_star_left x y z, C.bullet_star x z y]

/-- Derived left-commutativity $x \bullet (y \bullet z) = y \bullet (x \bullet z)$ of `C.bullet`. -/
theorem bullet_left_comm (C : ComTriAlgebra R A) (x y z : A) :
    C.bullet x (C.bullet y z) = C.bullet y (C.bullet x z) := by
  rw [← C.bullet_assoc x y z, C.bullet_comm x y, C.bullet_assoc y x z]

/-- Derived right-commutativity $(x \bullet y) \bullet z = (x \bullet z) \bullet y$ of
`C.bullet`. -/
theorem bullet_right_comm (C : ComTriAlgebra R A) (x y z : A) :
    C.bullet (C.bullet x y) z = C.bullet (C.bullet x z) y := by
  rw [C.bullet_assoc x y z, C.bullet_comm y z, ← C.bullet_assoc x z y]

/-- The underlying operations `(C.star, C.bullet)` satisfy `RotaBaxter.IsComTriPair`. -/
theorem isComTriPair (C : ComTriAlgebra R A) : IsComTriPair C.star C.bullet :=
  ⟨C.star_star', C.star_right_comm', C.bullet_comm', C.bullet_assoc', C.star_bullet',
    C.bullet_star'⟩

/-- Forgetful Perm algebra structure $(A, \ast)$ underlying a commutative triassociative algebra
$C$. -/
def toPermAlgebra (C : ComTriAlgebra R A) : PermAlgebra R A :=
  PermAlgebra.ofIsPermOp C.star C.isComTriPair.isPermOp

theorem toPermAlgebra_def (C : ComTriAlgebra R A) :
    C.toPermAlgebra = PermAlgebra.ofIsPermOp C.star C.isComTriPair.isPermOp := by
  rfl

@[simp, grind =]
theorem toPermAlgebra_star (C : ComTriAlgebra R A) :
    C.toPermAlgebra.star = C.star := by
  simp only [toPermAlgebra_def, PermAlgebra.ofIsPermOp_star]

@[grind =]
theorem toPermAlgebra_star_apply (C : ComTriAlgebra R A) (x y : A) :
    C.toPermAlgebra.star x y = C.star x y := by
  rw [toPermAlgebra_star]

/-- Constructs a `RotaBaxter.ComTriAlgebra` from two $R$-bilinear operations satisfying
`RotaBaxter.IsComTriPair`. -/
def ofIsComTriPair (star bullet : A →ₗ[R] A →ₗ[R] A) (h : IsComTriPair star bullet) :
    ComTriAlgebra R A :=
  ⟨star, bullet, h.star_star, h.star_right_comm, h.bullet_comm, h.bullet_assoc, h.star_bullet,
    h.bullet_star⟩

theorem ofIsComTriPair_def (star bullet : A →ₗ[R] A →ₗ[R] A) (h : IsComTriPair star bullet) :
    ofIsComTriPair star bullet h =
      ⟨star, bullet, h.star_star, h.star_right_comm, h.bullet_comm, h.bullet_assoc, h.star_bullet,
        h.bullet_star⟩ := by
  rfl

@[simp, grind =]
theorem ofIsComTriPair_star (star bullet : A →ₗ[R] A →ₗ[R] A) (h : IsComTriPair star bullet) :
    (ofIsComTriPair star bullet h).star = star := by
  rfl

@[simp, grind =]
theorem ofIsComTriPair_bullet (star bullet : A →ₗ[R] A →ₗ[R] A) (h : IsComTriPair star bullet) :
    (ofIsComTriPair star bullet h).bullet = bullet := by
  rfl

@[grind =]
theorem ofIsComTriPair_star_apply (star bullet : A →ₗ[R] A →ₗ[R] A)
    (h : IsComTriPair star bullet) (x y : A) :
    (ofIsComTriPair star bullet h).star x y = star x y := by
  rfl

@[grind =]
theorem ofIsComTriPair_bullet_apply (star bullet : A →ₗ[R] A →ₗ[R] A)
    (h : IsComTriPair star bullet) (x y : A) :
    (ofIsComTriPair star bullet h).bullet x y = bullet x y := by
  rfl

/-- Trivial commutative triassociative algebra structure on $A$ with $\ast = 0$ and
$\bullet = 0$. -/
instance instZero : Zero (ComTriAlgebra R A) :=
  ⟨ofIsComTriPair 0 0 isComTriPair_zero⟩

/-- Default inhabited instance on `RotaBaxter.ComTriAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (ComTriAlgebra R A) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_star : (0 : ComTriAlgebra R A).star = 0 := by
  rfl

@[simp, grind =]
theorem zero_bullet : (0 : ComTriAlgebra R A).bullet = 0 := by
  rfl

@[grind =]
theorem zero_star_apply (x y : A) : (0 : ComTriAlgebra R A).star x y = 0 := by
  rfl

@[grind =]
theorem zero_bullet_apply (x y : A) : (0 : ComTriAlgebra R A).bullet x y = 0 := by
  rfl

/-- Scalar action of $R$ on `RotaBaxter.ComTriAlgebra R A` scaling both `star` and `bullet` by
$r \in R$. -/
instance instMulAction : MulAction R (ComTriAlgebra R A) where
  smul r C := ofIsComTriPair (r • C.star) (r • C.bullet) (C.isComTriPair.smul r)
  one_smul C := by
    exact ext (fun x y ↦ one_smul R (C.star x y)) fun x y ↦ one_smul R (C.bullet x y)
  mul_smul r s C := by
    exact ext (fun x y ↦ mul_smul r s (C.star x y)) fun x y ↦ mul_smul r s (C.bullet x y)

@[simp, grind =]
theorem smul_star (r : R) (C : ComTriAlgebra R A) :
    (r • C).star = r • C.star := by
  rfl

@[simp, grind =]
theorem smul_bullet (r : R) (C : ComTriAlgebra R A) :
    (r • C).bullet = r • C.bullet := by
  rfl

@[grind =]
theorem smul_star_apply (r : R) (C : ComTriAlgebra R A) (x y : A) :
    (r • C).star x y = r • C.star x y := by
  rfl

@[grind =]
theorem smul_bullet_apply (r : R) (C : ComTriAlgebra R A) (x y : A) :
    (r • C).bullet x y = r • C.bullet x y := by
  rfl

end ComTriAlgebra

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines both `star` and `bullet`
operations between $(A, \ast_1, \bullet_1)$ and $(B, \ast_2, \bullet_2)$. -/
def IsComTriHom (star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A) (star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B)
    (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (star₁ x y) = star₂ (f x) (f y)) ∧
    (∀ x y : A, f (bullet₁ x y) = bullet₂ (f x) (f y))

theorem isComTriHom_def (star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A) (star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B)
    (f : A →ₗ[R] B) :
    IsComTriHom star₁ bullet₁ star₂ bullet₂ f =
      ((∀ x y : A, f (star₁ x y) = star₂ (f x) (f y)) ∧
        (∀ x y : A, f (bullet₁ x y) = bullet₂ (f x) (f y))) := by
  rfl

/-- Definitional characterization of `RotaBaxter.IsComTriHom`. -/
theorem isComTriHom_iff {star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A}
    {star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsComTriHom star₁ bullet₁ star₂ bullet₂ f ↔
      (∀ x y : A, f (star₁ x y) = star₂ (f x) (f y)) ∧
        (∀ x y : A, f (bullet₁ x y) = bullet₂ (f x) (f y)) := by
  rfl

/-- Applying an `RotaBaxter.IsComTriHom` map to a `star₁` product. -/
theorem IsComTriHom.map_star {star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A}
    {star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsComTriHom star₁ bullet₁ star₂ bullet₂ f) (x y : A) :
    f (star₁ x y) = star₂ (f x) (f y) :=
  hf.1 x y

/-- Applying an `RotaBaxter.IsComTriHom` map to a `bullet₁` product. -/
theorem IsComTriHom.map_bullet {star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A}
    {star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsComTriHom star₁ bullet₁ star₂ bullet₂ f) (x y : A) :
    f (bullet₁ x y) = bullet₂ (f x) (f y) :=
  hf.2 x y

/-- Every `RotaBaxter.IsComTriHom` restricts to `RotaBaxter.IsPermHom` on the `star` operations. -/
theorem IsComTriHom.isPermHom {star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A}
    {star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsComTriHom star₁ bullet₁ star₂ bullet₂ f) :
    IsPermHom star₁ star₂ f := by
  rw [isPermHom_iff]
  exact hf.map_star

/-- The zero $R$-linear map satisfies `RotaBaxter.IsComTriHom` between any pairs of $R$-bilinear
operations. -/
theorem isComTriHom_zero (star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A)
    (star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B) :
    IsComTriHom star₁ bullet₁ star₂ bullet₂ (0 : A →ₗ[R] B) :=
  ⟨fun _ _ ↦ (star₂.map_zero₂ 0).symm, fun _ _ ↦ (bullet₂.map_zero₂ 0).symm⟩

/-- The identity $R$-linear map satisfies `RotaBaxter.IsComTriHom` for any pair of $R$-bilinear
operations. -/
theorem isComTriHom_id (star bullet : A →ₗ[R] A →ₗ[R] A) :
    IsComTriHom star bullet star bullet (LinearMap.id : A →ₗ[R] A) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of $R$-linear maps preserves `RotaBaxter.IsComTriHom`. -/
theorem IsComTriHom.comp {star₁ bullet₁ : A →ₗ[R] A →ₗ[R] A}
    {star₂ bullet₂ : B →ₗ[R] B →ₗ[R] B} {star₃ bullet₃ : D →ₗ[R] D →ₗ[R] D}
    {g : B →ₗ[R] D} {f : A →ₗ[R] B}
    (hg : IsComTriHom star₂ bullet₂ star₃ bullet₃ g)
    (hf : IsComTriHom star₁ bullet₁ star₂ bullet₂ f) :
    IsComTriHom star₁ bullet₁ star₃ bullet₃ (g.comp f) :=
  ⟨fun x y ↦ by rw [LinearMap.comp_apply, hf.1 x y, hg.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2 x y, hg.2 (f x) (f y)]; rfl⟩

/-- Bundled $R$-linear homomorphism between commutative triassociative algebras $C_1$ on $A$ and
$C_2$ on $B$, preserving both `star` and `bullet`. -/
structure ComTriHom (C₁ : ComTriAlgebra R A) (C₂ : ComTriAlgebra R B)
    extends A →ₗ[R] B where
  /-- Compatibility with the Perm operation $\ast$. -/
  map_star' : ∀ x y : A, toFun (C₁.star x y) = C₂.star (toFun x) (toFun y)
  /-- Compatibility with the commutative associative operation $\bullet$. -/
  map_bullet' : ∀ x y : A, toFun (C₁.bullet x y) = C₂.bullet (toFun x) (toFun y)

namespace ComTriHom

variable {C₁ : ComTriAlgebra R A} {C₂ : ComTriAlgebra R B} {C₃ : ComTriAlgebra R D}

attribute [coe] ComTriHom.toLinearMap

/-- Function-like coercion from `RotaBaxter.ComTriHom C₁ C₂` to functions $A \to B$. -/
instance instFunLike : FunLike (ComTriHom C₁ C₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _, _⟩
    rcases g with ⟨gₗ, _, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

/-- $R$-linear map class instance on `RotaBaxter.ComTriHom C₁ C₂`. -/
instance instLinearMapClass : LinearMapClass (ComTriHom C₁ C₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `RotaBaxter.ComTriHom C₁ C₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (ComTriHom C₁ C₂) (A →ₗ[R] B) where
  coe := ComTriHom.toLinearMap

/-- Two commutative triassociative homomorphisms are equal if they agree pointwise on $A$. -/
@[ext]
theorem ext {f g : ComTriHom C₁ C₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, norm_cast]
theorem coe_toLinearMap (f : ComTriHom C₁ C₂) : ⇑f.toLinearMap = f := by
  rfl

theorem toLinearMap_apply (f : ComTriHom C₁ C₂) (x : A) : f.toLinearMap x = f x := by
  rfl

@[simp, grind =]
theorem mk_apply (f : A →ₗ[R] B)
    (hstar : ∀ x y : A, f (C₁.star x y) = C₂.star (f x) (f y))
    (hbullet : ∀ x y : A, f (C₁.bullet x y) = C₂.bullet (f x) (f y)) (x : A) :
    (ComTriHom.mk f hstar hbullet) x = f x := by
  rfl

@[simp, grind =]
theorem map_star (f : ComTriHom C₁ C₂) (x y : A) :
    f (C₁.star x y) = C₂.star (f x) (f y) :=
  f.map_star' x y

@[simp, grind =]
theorem map_bullet (f : ComTriHom C₁ C₂) (x y : A) :
    f (C₁.bullet x y) = C₂.bullet (f x) (f y) :=
  f.map_bullet' x y

/-- The underlying $R$-linear map of a `RotaBaxter.ComTriHom` satisfies `RotaBaxter.IsComTriHom`. -/
theorem isComTriHom (f : ComTriHom C₁ C₂) :
    IsComTriHom C₁.star C₁.bullet C₂.star C₂.bullet f.toLinearMap :=
  ⟨f.map_star, f.map_bullet⟩

/-- Bundles an $R$-linear map satisfying `RotaBaxter.IsComTriHom` as a `RotaBaxter.ComTriHom`. -/
def ofIsComTriHom (f : A →ₗ[R] B)
    (hf : IsComTriHom C₁.star C₁.bullet C₂.star C₂.bullet f) : ComTriHom C₁ C₂ :=
  ⟨f, hf.map_star, hf.map_bullet⟩

theorem ofIsComTriHom_def (f : A →ₗ[R] B)
    (hf : IsComTriHom C₁.star C₁.bullet C₂.star C₂.bullet f) :
    ofIsComTriHom (C₁ := C₁) (C₂ := C₂) f hf = ⟨f, hf.map_star, hf.map_bullet⟩ := by
  rfl

@[simp, grind =]
theorem ofIsComTriHom_apply (f : A →ₗ[R] B)
    (hf : IsComTriHom C₁.star C₁.bullet C₂.star C₂.bullet f) (x : A) :
    ofIsComTriHom (C₁ := C₁) (C₂ := C₂) f hf x = f x := by
  rfl

@[simp, grind =]
theorem toLinearMap_ofIsComTriHom (f : A →ₗ[R] B)
    (hf : IsComTriHom C₁.star C₁.bullet C₂.star C₂.bullet f) :
    (ofIsComTriHom (C₁ := C₁) (C₂ := C₂) f hf).toLinearMap = f := by
  rfl

/-- Forgetful Perm homomorphism underlying a `RotaBaxter.ComTriHom`. -/
def toPermHom (f : ComTriHom C₁ C₂) : PermHom C₁.toPermAlgebra C₂.toPermAlgebra :=
  PermHom.ofIsPermHom f.toLinearMap (by
    rw [isPermHom_iff]
    intro x y
    simp only [ComTriAlgebra.toPermAlgebra_star, toLinearMap_apply, f.map_star x y])

theorem toPermHom_def (f : ComTriHom C₁ C₂) :
    f.toPermHom = PermHom.ofIsPermHom f.toLinearMap (by
      rw [isPermHom_iff]
      intro x y
      simp only [ComTriAlgebra.toPermAlgebra_star, toLinearMap_apply, f.map_star x y]) := by
  rfl

@[simp, grind =]
theorem toPermHom_apply (f : ComTriHom C₁ C₂) (x : A) :
    f.toPermHom x = f x := by
  rw [toPermHom_def, PermHom.ofIsPermHom_apply, toLinearMap_apply]

@[simp, grind =]
theorem toLinearMap_toPermHom (f : ComTriHom C₁ C₂) :
    f.toPermHom.toLinearMap = f.toLinearMap := by
  rw [toPermHom_def, PermHom.toLinearMap_ofIsPermHom]

/-- Zero `RotaBaxter.ComTriHom` sending every element to $0$. -/
instance instZero : Zero (ComTriHom C₁ C₂) :=
  ⟨ofIsComTriHom 0 (isComTriHom_zero C₁.star C₁.bullet C₂.star C₂.bullet)⟩

/-- Default inhabited instance on `RotaBaxter.ComTriHom C₁ C₂` given by the zero morphism. -/
instance instInhabited : Inhabited (ComTriHom C₁ C₂) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply (x : A) : (0 : ComTriHom C₁ C₂) x = 0 := by
  rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : ComTriHom C₁ C₂).toLinearMap = 0 := by
  rfl

variable (C₁) in
/-- Identity `RotaBaxter.ComTriHom` on $C_1$. -/
def id : ComTriHom C₁ C₁ :=
  ofIsComTriHom LinearMap.id (isComTriHom_id C₁.star C₁.bullet)

theorem id_def : id C₁ = ofIsComTriHom LinearMap.id (isComTriHom_id C₁.star C₁.bullet) := by
  rfl

@[simp, grind =]
theorem id_apply (x : A) : id C₁ x = x := by
  rfl

@[simp, grind =]
theorem toLinearMap_id : (id C₁).toLinearMap = LinearMap.id := by
  rfl

/-- Composition of commutative triassociative homomorphisms. -/
def comp (g : ComTriHom C₂ C₃) (f : ComTriHom C₁ C₂) : ComTriHom C₁ C₃ :=
  ofIsComTriHom (g.toLinearMap.comp f.toLinearMap) (g.isComTriHom.comp f.isComTriHom)

theorem comp_def (g : ComTriHom C₂ C₃) (f : ComTriHom C₁ C₂) :
    g.comp f =
      ofIsComTriHom (g.toLinearMap.comp f.toLinearMap) (g.isComTriHom.comp f.isComTriHom) := by
  rfl

@[simp, grind =]
theorem comp_apply (g : ComTriHom C₂ C₃) (f : ComTriHom C₁ C₂) (x : A) :
    g.comp f x = g (f x) := by
  rfl

@[simp, grind =]
theorem toLinearMap_comp (g : ComTriHom C₂ C₃) (f : ComTriHom C₁ C₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  rfl

/-- Associativity of composition of `RotaBaxter.ComTriHom` morphisms. -/
theorem comp_assoc {E : Type*} [AddCommMonoid E] [Module R E] {C₄ : ComTriAlgebra R E}
    (h : ComTriHom C₃ C₄) (g : ComTriHom C₂ C₃) (f : ComTriHom C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun x ↦ by simp only [comp_apply]

@[simp, grind =]
theorem id_comp (f : ComTriHom C₁ C₂) : (id C₂).comp f = f :=
  ext fun x ↦ by simp only [comp_apply, id_apply]

@[simp, grind =]
theorem comp_id (f : ComTriHom C₁ C₂) : f.comp (id C₁) = f :=
  ext fun x ↦ by simp only [comp_apply, id_apply]

end ComTriHom

end ComTriSemiring

section ComTriCommSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

variable (R A) in
/-- Diagonal multiplication `(LinearMap.mul R A, LinearMap.mul R A)` on a non-unital commutative
semiring with $R$-bilinear scalar compatibility satisfies `RotaBaxter.IsComTriPair`. -/
theorem isComTriPair_mul :
    IsComTriPair (LinearMap.mul R A) (LinearMap.mul R A) :=
  ⟨fun x y z ↦ mul_assoc x y z,
    fun x y z ↦ congrArg (x * ·) (mul_comm y z),
    fun x y ↦ mul_comm x y,
    fun x y z ↦ mul_assoc x y z,
    fun _ _ _ ↦ rfl,
    fun x y z ↦ mul_assoc x y z⟩

namespace ComTriAlgebra

variable (R A) in
/-- Diagonal commutative triassociative algebra structure on any non-unital commutative semiring
$A$ with $R$-bilinear multiplication, setting both `star` and `bullet` to `LinearMap.mul R A`. -/
def ofCommSemiring : ComTriAlgebra R A :=
  ofIsComTriPair (LinearMap.mul R A) (LinearMap.mul R A) (isComTriPair_mul R A)

variable (R A) in
theorem ofCommSemiring_def :
    ofCommSemiring R A =
      ofIsComTriPair (LinearMap.mul R A) (LinearMap.mul R A) (isComTriPair_mul R A) := by
  rfl

variable (R A) in
@[simp, grind =]
theorem ofCommSemiring_star :
    (ofCommSemiring R A).star = LinearMap.mul R A := by
  rfl

variable (R A) in
@[simp, grind =]
theorem ofCommSemiring_bullet :
    (ofCommSemiring R A).bullet = LinearMap.mul R A := by
  rfl

@[grind =]
theorem ofCommSemiring_star_apply (x y : A) :
    (ofCommSemiring R A).star x y = x * y := by
  rfl

@[grind =]
theorem ofCommSemiring_bullet_apply (x y : A) :
    (ofCommSemiring R A).bullet x y = x * y := by
  rfl

variable (R A) in
@[simp, grind =]
theorem toPermAlgebra_ofCommSemiring :
    (ofCommSemiring R A).toPermAlgebra = PermAlgebra.ofCommSemiring R A := by
  ext x y
  simp only [toPermAlgebra_star, ofCommSemiring_star, PermAlgebra.ofCommSemiring_star]

end ComTriAlgebra

end ComTriCommSemiring

end RotaBaxter

/-! ### 2. `[Nontrivial]` positive and negative witnesses on product modules -/

namespace Prod

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The $R$-bilinear first-coordinate product $(a_1, b_1) \bullet_1 (a_2, b_2) = (a_1 a_2, 0)$ on
$R \times R$. -/
def fstMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem fstMul_def :
    fstMul R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) := by
  rfl

@[simp, grind =]
theorem fstMul_apply (x y : R × R) :
    fstMul R x y = (x.1 * y.1, 0) := by
  rfl

/-- `(Prod.rightPermMul R, Prod.fstMul R)` satisfies all six commutative triassociative identities
on $R \times R$. -/
theorem isComTriPair_rightPermMul_fstMul :
    RotaBaxter.IsComTriPair (rightPermMul R) (fstMul R) := by
  rw [RotaBaxter.isComTriPair_iff]
  refine ⟨(isPermOp_rightPermMul R).star_star, (isPermOp_rightPermMul R).star_right_comm,
    fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [fstMul_apply]
    exact Prod.ext (mul_comm x.1 y.1) rfl
  · simp only [fstMul_apply]
    exact Prod.ext (mul_assoc x.1 y.1 z.1) rfl
  · simp only [rightPermMul_apply, fstMul_apply]
  · simp only [rightPermMul_apply, fstMul_apply]
    exact Prod.ext (mul_assoc x.1 y.1 z.1) (zero_mul z.1)

/-- Genuine non-commutative `RotaBaxter.ComTriAlgebra` structure on $R \times R$ with
$(a_1, b_1) \ast (a_2, b_2) = (a_1 a_2, b_1 a_2)$ and
$(a_1, b_1) \bullet (a_2, b_2) = (a_1 a_2, 0)$. -/
def comTriAlgebra : RotaBaxter.ComTriAlgebra R (R × R) :=
  RotaBaxter.ComTriAlgebra.ofIsComTriPair (rightPermMul R) (fstMul R)
    (isComTriPair_rightPermMul_fstMul R)

theorem comTriAlgebra_def :
    comTriAlgebra R =
      RotaBaxter.ComTriAlgebra.ofIsComTriPair (rightPermMul R) (fstMul R)
        (isComTriPair_rightPermMul_fstMul R) := by
  rfl

@[simp, grind =]
theorem comTriAlgebra_star :
    (comTriAlgebra R).star = rightPermMul R := by
  rw [comTriAlgebra_def, RotaBaxter.ComTriAlgebra.ofIsComTriPair_star]

@[simp, grind =]
theorem comTriAlgebra_bullet :
    (comTriAlgebra R).bullet = fstMul R := by
  rw [comTriAlgebra_def, RotaBaxter.ComTriAlgebra.ofIsComTriPair_bullet]

@[grind =]
theorem comTriAlgebra_star_apply (x y : R × R) :
    (comTriAlgebra R).star x y = (x.1 * y.1, x.2 * y.1) := by
  rw [comTriAlgebra_star, rightPermMul_apply]

@[grind =]
theorem comTriAlgebra_bullet_apply (x y : R × R) :
    (comTriAlgebra R).bullet x y = (x.1 * y.1, 0) := by
  rw [comTriAlgebra_bullet, fstMul_apply]

@[simp, grind =]
theorem toPermAlgebra_comTriAlgebra :
    (comTriAlgebra R).toPermAlgebra = rightPermAlgebra R := by
  apply RotaBaxter.PermAlgebra.ext
  intro x y
  simp only [RotaBaxter.ComTriAlgebra.toPermAlgebra_star, comTriAlgebra_star,
    rightPermAlgebra_star]

/-- Over any nontrivial commutative semiring $R$, `(Prod.comTriAlgebra R).star` and
`(Prod.comTriAlgebra R).bullet` are distinct operations ($(0, 1) \neq (0, 0)$ at
$((0, 1), (1, 0))$). -/
theorem comTriAlgebra_star_ne_bullet [Nontrivial R] :
    (comTriAlgebra R).star ≠ (comTriAlgebra R).bullet := by
  intro h
  have h2 := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (0, 1) (1, 0)).2) h
  simp only [comTriAlgebra_star, rightPermMul_apply, mul_one, comTriAlgebra_bullet,
    fstMul_apply] at h2
  exact one_ne_zero h2

/-- Over any nontrivial commutative semiring $R$, `(Prod.comTriAlgebra R).star` is genuinely
non-commutative: $(0, 1) \ast (1, 0) = (0, 1) \neq (0, 0) = (1, 0) \ast (0, 1)$. -/
theorem comTriAlgebra_star_not_comm [Nontrivial R] :
    (comTriAlgebra R).star (0, 1) (1, 0) ≠ (comTriAlgebra R).star (1, 0) (0, 1) := by
  simpa only [comTriAlgebra_star, rightPermAlgebra_star] using rightPermAlgebra_star_not_comm R

/-- Over any nontrivial commutative semiring $R$, $R \times R$ carries a `RotaBaxter.ComTriAlgebra`
structure with $\ast \neq \bullet$ and non-commutative $\ast$. -/
theorem exists_noncomm_comTriAlgebra [Nontrivial R] :
    ∃ C : RotaBaxter.ComTriAlgebra R (R × R),
      C.star ≠ C.bullet ∧ ∃ x y : R × R, C.star x y ≠ C.star y x :=
  ⟨comTriAlgebra R, comTriAlgebra_star_ne_bullet R, (0, 1), (1, 0),
    comTriAlgebra_star_not_comm R⟩

end CommSemiring

end Prod

namespace RotaBaxter

section IntComTriCounterexamples

/-- On $\mathbb{Z} \times \mathbb{Z}$, `Prod.leftMul ℤ` cannot be completed to a commutative
triassociative pair `(Prod.leftMul ℤ, bullet)` for any bilinear map `bullet`. -/
theorem not_isComTriPair_prod_leftMul
    (bullet : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) :
    ¬ IsComTriPair (Prod.leftMul ℤ) bullet :=
  fun h ↦ not_isPermOp_prod_leftMul h.isPermOp

/-- Although `Prod.rightPermMul ℤ` is a Perm operation and `0` is commutative and associative,
`(Prod.rightPermMul ℤ, 0)` fails the absorption law $x \ast (y \bullet z) = x \ast (y \ast z)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem not_isComTriPair_prod_rightPermMul_zero :
    ¬ IsComTriPair (Prod.rightPermMul ℤ) 0 := by
  intro h
  have h1 := congrArg Prod.fst (h.star_bullet (1, 0) (1, 0) (1, 0))
  simp only [LinearMap.zero_apply, map_zero, Prod.fst_zero, Prod.rightPermMul_apply, mul_one] at h1
  exact zero_ne_one h1

/-- Scaling by $2$ on $\mathbb{Z} \times \mathbb{Z}$ fails `RotaBaxter.IsComTriHom` for
`Prod.comTriAlgebra ℤ`. -/
theorem not_isComTriHom_two_smul_id_prod :
    ¬ IsComTriHom (Prod.comTriAlgebra ℤ).star (Prod.comTriAlgebra ℤ).bullet
      (Prod.comTriAlgebra ℤ).star (Prod.comTriAlgebra ℤ).bullet
      ((2 : ℤ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))) := by
  intro h
  have hp := h.isPermHom
  simp only [Prod.comTriAlgebra_star, ← Prod.rightPermAlgebra_star] at hp
  exact not_isPermHom_two_smul_id_prod hp

end IntComTriCounterexamples

end RotaBaxter
