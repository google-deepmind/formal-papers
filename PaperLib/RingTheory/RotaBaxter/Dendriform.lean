module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

/-!
# Dendriform Rings, Dendriform Algebras, Total Associativity, and Pre-Lie Bridges

This module develops Loday's dendriform rings and dendriform algebras over commutative semirings
and commutative rings in both bundled (`DendriformAlgebra`) and typeclass (`DendriformRing`,
`DendriformModule`) presentations, together with explicit conversions between the two APIs,
opposite involutions, total associative multiplications (`DendriformAlgebra.Assoc` and
`DendriformTotal`), bundled morphisms (`DendriformHom`), bridges to Mathlib's left pre-Lie and
Lie-admissible algebras (`DendriformAlgebra.PreLie` and `DendriformPreLie`), nontrivial
realizations on product rings, and negative counterexamples on $\mathbb{Z}$.

## Main definitions

- `IsDendriformPair`, `DendriformAlgebra`, `DendriformAlgebra.op`, `DendriformAlgebra.opEquiv`,
  `DendriformAlgebra.totalMul`, `DendriformAlgebra.Assoc`: unbundled predicate and bundled carrier
  for pairs of $R$-bilinear operations $(\prec, \succ)$ satisfying Loday's three dendriform
  identities over a commutative semiring $R$, opposite involution, and associative total-product
  wrapper.
- `IsDendriformHom`, `DendriformHom`: unbundled predicate and bundled $R$-linear morphisms of
  dendriform algebras equipped with `FunLike`, `LinearMapClass`, identity, and composition.
- `DendriformAlgebra.preLie`, `DendriformAlgebra.PreLie`: left pre-Lie product
  $x \triangleright y = x \succ y - y \prec x$ over a commutative ring and carrier wrapper
  instantiating `LeftPreLieRing` and `LeftPreLieAlgebra`.
- `DendriformRing`, `DendriformModule`: typeclass presentations of dendriform rings (bi-additive
  $(\prec, \succ)$ on an additive commutative group) and dendriform $R$-algebras.
- `DendriformRing.toDendriformAlgebraInt`, `DendriformModule.toDendriformAlgebra`,
  `DendriformAlgebra.toDendriformRing`: conversions between typeclass and bundled dendriform
  structures.
- `DendriformTotal`, `DendriformPreLie`: type synonyms equipping any `DendriformRing` or
  `DendriformModule` with its total associative ring/algebra product and induced left pre-Lie
  ring/algebra product.
- `Prod.fstProjPrec`, `Prod.fstProjSucc`, `Prod.fstProjDendriformAlgebra`: explicit non-symmetric
  dendriform realization on $R \times R$.

## Main results

- `DendriformAlgebra.totalMul_assoc`, `DendriformTotal.instNonUnitalRing`: Loday's total
  associativity theorem for $x \ast y = x \prec y + x \succ y$.
- `DendriformAlgebra.preLie_assoc_symm`, `DendriformAlgebra.PreLie.instLeftPreLieRing`,
  `DendriformAlgebra.PreLie.instLeftPreLieAlgebra`, `DendriformAlgebra.PreLie.lie_val`:
  left-symmetry of the associator of $x \triangleright y = x \succ y - y \prec x$ and commutator
  compatibility with `totalMul`.
- `DendriformPreLie.instLeftPreLieRing`, `DendriformPreLie.instLeftPreLieAlgebra`,
  `DendriformPreLie.commutator_eq`: typeclass pre-Lie structures (factored through
  `DendriformRing.toDendriformAlgebraInt`) and equality of total and pre-Lie commutators.
- `Prod.isDendriformPair_fstProj`, `Prod.fstProjSucc_ne_zero`, `not_isDendriformPair_int_mul`:
  nontriviality of `Prod.fstProjDendriformAlgebra` over nontrivial commutative rings and failure of
  ordinary integer multiplication to be dendriform.

## References

- J.-L. Loday, *Dialgebras*, in *Dialgebras and Related Operads*, Lecture Notes in Mathematics,
  Vol. 1763, Springer, 2007, pp. 7–66, DOI: 10.1007/3-540-45328-8_2.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen
  Wissenschaften, Vol. 346, Springer, 2012, DOI: 10.1007/978-3-642-30362-3.
- M. Aguiar, *Pre-Poisson Algebras*, Letters in Mathematical Physics 54 (2000), 263–277,
  DOI: 10.1023/a:1010818119040.
- K. Ebrahimi-Fard, *Loday-Type Algebras and the Rota–Baxter Relation*, Letters in Mathematical
  Physics 61 (2002), 139–147, DOI: 10.1023/a:1020712215075.
- L. Guo, *An Introduction to Rota–Baxter Algebra*, Surveys of Modern Mathematics, Vol. 4,
  International Press, 2012, ISBN: 978-1-57146-253-4.
* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).
-/

public section

/-! ### 1. Loday's dendriform algebras and morphisms -/

section DendriformSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

/-- Two $R$-bilinear operations `prec` ($\prec$) and `succ` ($\succ$) on an $R$-module $A$ over a
commutative semiring $R$ form a dendriform pair if they satisfy Loday's three dendriform
identities:
1. $(x \prec y) \prec z = x \prec (y \prec z + y \succ z)$,
2. $(x \succ y) \prec z = x \succ (y \prec z)$,
3. $x \succ (y \succ z) = (x \prec y + x \succ y) \succ z$. -/
@[expose]
def IsDendriformPair (prec succ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
    (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
    (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z)

/-- Unfolding equality for `IsDendriformPair`. -/
theorem isDendriformPair_def (prec succ : A →ₗ[R] A →ₗ[R] A) :
    IsDendriformPair prec succ =
      ((∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z)) :=
  rfl

/-- Definitional characterization of `IsDendriformPair`. -/
@[grind =]
lemma isDendriformPair_iff {prec succ : A →ₗ[R] A →ₗ[R] A} :
    IsDendriformPair prec succ ↔
      (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z) :=
  Iff.rfl

/-- The pair of zero bilinear maps on any $R$-module forms a dendriform pair. -/
theorem isDendriformPair_zero :
    IsDendriformPair (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Scaling both operations of a dendriform pair by a scalar $r \in R$ preserves the dendriform
identities. -/
theorem IsDendriformPair.smul {prec succ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDendriformPair prec succ) (r : R) :
    IsDendriformPair (r • prec) (r • succ) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ← smul_add, map_smul, h₁ x y z]
  · simp only [LinearMap.smul_apply, map_smul, h₂ x y z]
  · simp only [LinearMap.smul_apply, ← smul_add, map_smul, h₃ x y z]

/-- Swapping and flipping the two operations of a dendriform pair yields the opposite dendriform
pair $(y \succ x, y \prec x)$. -/
theorem IsDendriformPair.op {prec succ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDendriformPair prec succ) :
    IsDendriformPair succ.flip prec.flip := by
  rcases h with ⟨h₁, h₂, h₃⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [LinearMap.flip_apply, add_comm] using h₃ z y x
  · simpa only [LinearMap.flip_apply] using (h₂ z y x).symm
  · simpa only [LinearMap.flip_apply, add_comm] using h₁ z y x

variable (R A) in
/-- A dendriform algebra structure on an $R$-module $A$ over a commutative semiring $R$, consisting
of two $R$-bilinear operations `prec` ($\prec$) and `succ` ($\succ$) satisfying Loday's three
dendriform identities. -/
structure DendriformAlgebra where
  /-- The left dendriform operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The right dendriform operation $\succ : A \to_R A \to_R A$. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- First dendriform identity $(x \prec y) \prec z = x \prec (y \prec z + y \succ z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)
  /-- Second dendriform identity $(x \succ y) \prec z = x \succ (y \prec z)$. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  /-- Third dendriform identity $x \succ (y \succ z) = (x \prec y + x \succ y) \succ z$. -/
  succ_succ' : ∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z

namespace DendriformAlgebra

/-- Two dendriform algebra structures on $A$ are equal if their `prec` and `succ` operations agree
pointwise. -/
@[ext]
theorem ext {D₁ D₂ : DendriformAlgebra R A}
    (hprec : ∀ x y : A, D₁.prec x y = D₂.prec x y)
    (hsucc : ∀ x y : A, D₁.succ x y = D₂.succ x y) : D₁ = D₂ := by
  rcases D₁ with ⟨p₁, s₁, h₁, h₂, h₃⟩
  rcases D₂ with ⟨p₂, s₂, g₁, g₂, g₃⟩
  obtain rfl : p₁ = p₂ := LinearMap.ext₂ hprec
  obtain rfl : s₁ = s₂ := LinearMap.ext₂ hsucc
  rfl

/-- First dendriform identity $(x \prec y) \prec z = x \prec (y \prec z + y \succ z)$. -/
theorem prec_prec (D : DendriformAlgebra R A) (x y z : A) :
    D.prec (D.prec x y) z = D.prec x (D.prec y z + D.succ y z) :=
  D.prec_prec' x y z

/-- Second dendriform identity $(x \succ y) \prec z = x \succ (y \prec z)$. -/
theorem prec_succ (D : DendriformAlgebra R A) (x y z : A) :
    D.prec (D.succ x y) z = D.succ x (D.prec y z) :=
  D.prec_succ' x y z

/-- Third dendriform identity $x \succ (y \succ z) = (x \prec y + x \succ y) \succ z$. -/
theorem succ_succ (D : DendriformAlgebra R A) (x y z : A) :
    D.succ x (D.succ y z) = D.succ (D.prec x y + D.succ x y) z :=
  D.succ_succ' x y z

/-- The underlying operations `(D.prec, D.succ)` of a `DendriformAlgebra` satisfy
`IsDendriformPair`. -/
theorem isDendriformPair (D : DendriformAlgebra R A) :
    IsDendriformPair D.prec D.succ :=
  ⟨D.prec_prec', D.prec_succ', D.succ_succ'⟩

/-- Constructs a `DendriformAlgebra` from two $R$-bilinear maps satisfying `IsDendriformPair`. -/
@[expose]
def ofIsDendriformPair (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) : DendriformAlgebra R A where
  prec := prec
  succ := succ
  prec_prec' := h.1
  prec_succ' := h.2.1
  succ_succ' := h.2.2

/-- Unfolding equality for `DendriformAlgebra.ofIsDendriformPair`. -/
theorem ofIsDendriformPair_def (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) :
    ofIsDendriformPair prec succ h = ⟨prec, succ, h.1, h.2.1, h.2.2⟩ :=
  rfl

/-- The `prec` bilinear map of `ofIsDendriformPair prec succ h` is `prec`. -/
@[simp, grind =]
theorem ofIsDendriformPair_prec (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) :
    (ofIsDendriformPair prec succ h).prec = prec :=
  rfl

/-- The `succ` bilinear map of `ofIsDendriformPair prec succ h` is `succ`. -/
@[simp, grind =]
theorem ofIsDendriformPair_succ (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) :
    (ofIsDendriformPair prec succ h).succ = succ :=
  rfl

/-- Pointwise evaluation of `(ofIsDendriformPair prec succ h).prec`. -/
@[grind =]
theorem ofIsDendriformPair_prec_apply (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) (x y : A) :
    (ofIsDendriformPair prec succ h).prec x y = prec x y :=
  rfl

/-- Pointwise evaluation of `(ofIsDendriformPair prec succ h).succ`. -/
@[grind =]
theorem ofIsDendriformPair_succ_apply (prec succ : A →ₗ[R] A →ₗ[R] A)
    (h : IsDendriformPair prec succ) (x y : A) :
    (ofIsDendriformPair prec succ h).succ x y = succ x y :=
  rfl

/-- Trivial dendriform algebra structure on $A$ with $\prec = 0$ and $\succ = 0$. -/
instance instZero : Zero (DendriformAlgebra R A) where
  zero := ofIsDendriformPair 0 0 isDendriformPair_zero

/-- Default inhabited instance on `DendriformAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (DendriformAlgebra R A) where
  default := 0

/-- The `prec` operation of the zero dendriform algebra is `0`. -/
@[simp, grind =]
theorem zero_prec : (0 : DendriformAlgebra R A).prec = 0 :=
  rfl

/-- The `succ` operation of the zero dendriform algebra is `0`. -/
@[simp, grind =]
theorem zero_succ : (0 : DendriformAlgebra R A).succ = 0 :=
  rfl

/-- Pointwise evaluation of `(0 : DendriformAlgebra R A).prec`. -/
@[grind =]
theorem zero_prec_apply (x y : A) : (0 : DendriformAlgebra R A).prec x y = 0 :=
  rfl

/-- Pointwise evaluation of `(0 : DendriformAlgebra R A).succ`. -/
@[grind =]
theorem zero_succ_apply (x y : A) : (0 : DendriformAlgebra R A).succ x y = 0 :=
  rfl

/-- Scalar action of $R$ on `DendriformAlgebra R A` scaling both bilinear operations by
$r \in R$. -/
instance instMulAction : MulAction R (DendriformAlgebra R A) where
  smul r D := ofIsDendriformPair (r • D.prec) (r • D.succ) (D.isDendriformPair.smul r)
  one_smul D := ext (fun x y ↦ one_smul R (D.prec x y)) (fun x y ↦ one_smul R (D.succ x y))
  mul_smul r s D :=
    ext (fun x y ↦ mul_smul r s (D.prec x y)) (fun x y ↦ mul_smul r s (D.succ x y))

/-- Pointwise evaluation of `(r • D).prec`. -/
@[simp, grind =]
theorem smul_prec_apply (r : R) (D : DendriformAlgebra R A) (x y : A) :
    (r • D).prec x y = r • D.prec x y :=
  rfl

/-- Pointwise evaluation of `(r • D).succ`. -/
@[simp, grind =]
theorem smul_succ_apply (r : R) (D : DendriformAlgebra R A) (x y : A) :
    (r • D).succ x y = r • D.succ x y :=
  rfl

/-- The opposite dendriform algebra $D^{\mathrm{op}}$ on $A$, with $x \prec^{\mathrm{op}} y =
y \succ x$ and $x \succ^{\mathrm{op}} y = y \prec x$. -/
@[expose]
def op (D : DendriformAlgebra R A) : DendriformAlgebra R A :=
  ofIsDendriformPair D.succ.flip D.prec.flip D.isDendriformPair.op

/-- Unfolding equality for `DendriformAlgebra.op`. -/
theorem op_def (D : DendriformAlgebra R A) :
    D.op = ofIsDendriformPair D.succ.flip D.prec.flip D.isDendriformPair.op :=
  rfl

/-- Pointwise evaluation of `D.op.prec`. -/
@[simp, grind =]
theorem op_prec_apply (D : DendriformAlgebra R A) (x y : A) :
    D.op.prec x y = D.succ y x :=
  rfl

/-- Pointwise evaluation of `D.op.succ`. -/
@[simp, grind =]
theorem op_succ_apply (D : DendriformAlgebra R A) (x y : A) :
    D.op.succ x y = D.prec y x :=
  rfl

/-- Taking the opposite dendriform algebra twice recovers `D`. -/
@[simp, grind =]
theorem op_op (D : DendriformAlgebra R A) : D.op.op = D := by
  ext x y <;> rfl

/-- The involutive equivalence sending each dendriform algebra on $A$ to its opposite dendriform
algebra. -/
@[expose]
def opEquiv : DendriformAlgebra R A ≃ DendriformAlgebra R A where
  toFun := op
  invFun := op
  left_inv := op_op
  right_inv := op_op

/-- Unfolding equality for `DendriformAlgebra.opEquiv`. -/
theorem opEquiv_def :
    (opEquiv : DendriformAlgebra R A ≃ DendriformAlgebra R A) =
      ⟨op, op, op_op, op_op⟩ :=
  rfl

/-- Applying `opEquiv` to `D` gives `D.op`. -/
@[simp, grind =]
theorem opEquiv_apply (D : DendriformAlgebra R A) : opEquiv D = D.op :=
  rfl

/-- `opEquiv` is self-inverse. -/
@[simp, grind =]
theorem opEquiv_symm : (opEquiv : DendriformAlgebra R A ≃ DendriformAlgebra R A).symm = opEquiv :=
  rfl

/-- The total multiplication $x *_D y = x \prec y + x \succ y$ of a dendriform algebra $D$ as an
$R$-bilinear map on $A$. -/
@[expose]
def totalMul (D : DendriformAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  D.prec + D.succ

/-- Unfolding equality for `DendriformAlgebra.totalMul`. -/
theorem totalMul_def (D : DendriformAlgebra R A) :
    D.totalMul = D.prec + D.succ :=
  rfl

/-- Pointwise evaluation of `D.totalMul`. -/
@[simp, grind =]
theorem totalMul_apply (D : DendriformAlgebra R A) (x y : A) :
    D.totalMul x y = D.prec x y + D.succ x y :=
  rfl

/-- The total multiplication of the opposite dendriform algebra `D.op` reverses the arguments of
`D.totalMul`. -/
@[grind =]
theorem op_totalMul_apply (D : DendriformAlgebra R A) (x y : A) :
    D.op.totalMul x y = D.totalMul y x :=
  add_comm (D.succ y x) (D.prec y x)

/-- The total multiplication of the zero dendriform algebra structure is zero. -/
@[grind =]
theorem zero_totalMul : (0 : DendriformAlgebra R A).totalMul = 0 :=
  add_zero 0

/-- Scaling a dendriform algebra by `r : R` scales its total multiplication pointwise by `r`. -/
@[grind =]
theorem smul_totalMul_apply (r : R) (D : DendriformAlgebra R A) (x y : A) :
    (r • D).totalMul x y = r • D.totalMul x y :=
  (smul_add r (D.prec x y) (D.succ x y)).symm

/-- Loday's total associativity theorem: for any dendriform algebra $D$ over a commutative semiring
$R$, the total multiplication $x *_D y = x \prec y + x \succ y$ is associative. -/
theorem totalMul_assoc (D : DendriformAlgebra R A) (x y z : A) :
    D.totalMul (D.totalMul x y) z = D.totalMul x (D.totalMul y z) := by
  simp only [totalMul_apply, map_add, LinearMap.add_apply]
  rw [D.prec_prec x y z, D.prec_succ x y z, D.succ_succ x y z]
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Type wrapper equipping an $R$-module $A$ with the associative non-unital semiring (or ring)
structure induced by `D.totalMul` for a dendriform algebra $D$. -/
@[ext]
structure Assoc (D : DendriformAlgebra R A) where
  /-- Wraps an element of $A$ into `D.Assoc`. -/
  ofAssoc ::
  /-- Extracts the underlying element of $A$ from `D.Assoc`. -/
  val : A

namespace Assoc

variable {D : DendriformAlgebra R A}

/-- Wrapping `x.val` recovers `x`. -/
@[simp, grind =]
theorem ofAssoc_val (x : D.Assoc) : ofAssoc x.val = x :=
  rfl

/-- Injectivity of `Assoc.val`. -/
theorem val_injective : Function.Injective (val : D.Assoc → A) :=
  fun _ _ ↦ Assoc.ext

/-- Zero element of `D.Assoc`. -/
instance instZero : Zero D.Assoc := ⟨⟨0⟩⟩

/-- Inhabited instance on `D.Assoc` given by zero. -/
instance instInhabited : Inhabited D.Assoc := ⟨0⟩

/-- Addition on `D.Assoc` inherited from $A$. -/
instance instAdd : Add D.Assoc := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Scalar multiplication on `D.Assoc` inherited from $A$. -/
instance instSMul {S : Type*} [SMul S A] : SMul S D.Assoc := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Multiplication on `D.Assoc` given by the total dendriform product `D.totalMul`. -/
instance instMul : Mul D.Assoc := ⟨fun x y ↦ ⟨D.totalMul x.val y.val⟩⟩

/-- `val` sends `0` in `D.Assoc` to `0` in `A`. -/
@[simp, grind =]
theorem zero_val : (0 : D.Assoc).val = 0 :=
  rfl

/-- `val` preserves addition in `D.Assoc`. -/
@[simp, grind =]
theorem add_val (x y : D.Assoc) : (x + y).val = x.val + y.val :=
  rfl

/-- `val` preserves scalar multiplication in `D.Assoc`. -/
@[simp, grind =]
theorem smul_val {S : Type*} [SMul S A] (s : S) (x : D.Assoc) : (s • x).val = s • x.val :=
  rfl

/-- `val` evaluates multiplication in `D.Assoc` as `D.totalMul`. -/
@[simp, grind =]
theorem mul_val (x y : D.Assoc) : (x * y).val = D.totalMul x.val y.val :=
  rfl

/-- Additive commutative monoid structure on `D.Assoc`. -/
instance instAddCommMonoid : AddCommMonoid D.Assoc :=
  val_injective.addCommMonoid val rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Associative non-unital semiring structure on `D.Assoc` with product $x \prec y + x \succ y$. -/
instance instNonUnitalSemiring : NonUnitalSemiring D.Assoc where
  __ := instAddCommMonoid
  mul := (· * ·)
  left_distrib x y z := Assoc.ext (map_add (D.totalMul x.val) y.val z.val)
  right_distrib x y z := Assoc.ext (D.totalMul.map_add₂ x.val y.val z.val)
  zero_mul x := Assoc.ext (D.totalMul.map_zero₂ x.val)
  mul_zero x := Assoc.ext (map_zero (D.totalMul x.val))
  mul_assoc x y z := Assoc.ext (D.totalMul_assoc x.val y.val z.val)

/-- $R$-module structure on `D.Assoc` inherited from $A$. -/
instance instModule : Module R D.Assoc where
  one_smul x := Assoc.ext (one_smul R x.val)
  mul_smul r s x := Assoc.ext (mul_smul r s x.val)
  smul_zero r := Assoc.ext (smul_zero r)
  smul_add r x y := Assoc.ext (smul_add r x.val y.val)
  add_smul r s x := Assoc.ext (add_smul r s x.val)
  zero_smul x := Assoc.ext (zero_smul R x.val)

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `D.Assoc`. -/
instance instIsScalarTower : IsScalarTower R D.Assoc D.Assoc where
  smul_assoc r x y := Assoc.ext (D.totalMul.map_smul₂ r x.val y.val)

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `D.Assoc`. -/
instance instSMulCommClass : SMulCommClass R D.Assoc D.Assoc where
  smul_comm r x y := Assoc.ext ((D.totalMul x.val).map_smul r y.val).symm

end Assoc

end DendriformAlgebra

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines two pairs of $R$-bilinear
operations `(prec₁, succ₁)` and `(prec₂, succ₂)`. -/
@[expose]
def IsDendriformHom (prec₁ succ₁ : A →ₗ[R] A →ₗ[R] A)
    (prec₂ succ₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
    ∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y)

/-- Unfolding equality for `IsDendriformHom`. -/
theorem isDendriformHom_def (prec₁ succ₁ : A →ₗ[R] A →ₗ[R] A)
    (prec₂ succ₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsDendriformHom prec₁ succ₁ prec₂ succ₂ f =
      ((∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
        ∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y)) :=
  rfl

/-- Definitional characterization of `IsDendriformHom`. -/
@[grind =]
lemma isDendriformHom_iff {prec₁ succ₁ : A →ₗ[R] A →ₗ[R] A}
    {prec₂ succ₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsDendriformHom prec₁ succ₁ prec₂ succ₂ f ↔
      (∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
        ∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y) :=
  Iff.rfl

/-- The zero $R$-linear map satisfies `IsDendriformHom` between any bilinear operation pairs. -/
theorem isDendriformHom_zero (prec₁ succ₁ : A →ₗ[R] A →ₗ[R] A)
    (prec₂ succ₂ : B →ₗ[R] B →ₗ[R] B) :
    IsDendriformHom prec₁ succ₁ prec₂ succ₂ (0 : A →ₗ[R] B) :=
  ⟨fun _ _ ↦ (prec₂.map_zero₂ 0).symm, fun _ _ ↦ (succ₂.map_zero₂ 0).symm⟩

/-- The identity $R$-linear map satisfies `IsDendriformHom` for any bilinear operation pair. -/
theorem isDendriformHom_id (prec succ : A →ₗ[R] A →ₗ[R] A) :
    IsDendriformHom prec succ prec succ (LinearMap.id : A →ₗ[R] A) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of $R$-linear maps preserves `IsDendriformHom`. -/
theorem IsDendriformHom.comp {prec₁ succ₁ : A →ₗ[R] A →ₗ[R] A}
    {prec₂ succ₂ : B →ₗ[R] B →ₗ[R] B} {prec₃ succ₃ : C →ₗ[R] C →ₗ[R] C}
    {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsDendriformHom prec₂ succ₂ prec₃ succ₃ g)
    (hf : IsDendriformHom prec₁ succ₁ prec₂ succ₂ f) :
    IsDendriformHom prec₁ succ₁ prec₃ succ₃ (g.comp f) :=
  ⟨fun x y ↦ by rw [LinearMap.comp_apply, hf.1 x y, hg.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2 x y, hg.2 (f x) (f y)]; rfl⟩

/-- Bundled $R$-linear homomorphism between dendriform algebras $D_1$ on $A$ and $D_2$ on $B$,
preserving both `prec` and `succ`. -/
structure DendriformHom (D₁ : DendriformAlgebra R A) (D₂ : DendriformAlgebra R B)
    extends A →ₗ[R] B where
  /-- Compatibility with the left dendriform operation $\prec$. -/
  map_prec' : ∀ x y : A, toFun (D₁.prec x y) = D₂.prec (toFun x) (toFun y)
  /-- Compatibility with the right dendriform operation $\succ$. -/
  map_succ' : ∀ x y : A, toFun (D₁.succ x y) = D₂.succ (toFun x) (toFun y)

namespace DendriformHom

variable {D₁ : DendriformAlgebra R A} {D₂ : DendriformAlgebra R B} {D₃ : DendriformAlgebra R C}

attribute [coe] DendriformHom.toLinearMap

/-- Function-like coercion from `DendriformHom D₁ D₂` to functions $A \to B$. -/
instance instFunLike : FunLike (DendriformHom D₁ D₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _, _⟩
    rcases g with ⟨gₗ, _, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

/-- $R$-linear map class instance on `DendriformHom D₁ D₂`. -/
instance instLinearMapClass : LinearMapClass (DendriformHom D₁ D₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `DendriformHom D₁ D₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (DendriformHom D₁ D₂) (A →ₗ[R] B) where
  coe := DendriformHom.toLinearMap

/-- Two dendriform homomorphisms are equal if they agree at every element of $A$. -/
@[ext]
theorem ext {f g : DendriformHom D₁ D₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `f.toLinearMap` equals coercion of `f`. -/
@[simp, norm_cast]
theorem coe_toLinearMap (f : DendriformHom D₁ D₂) : ⇑f.toLinearMap = f :=
  rfl

/-- Pointwise evaluation of `f.toLinearMap`. -/
theorem toLinearMap_apply (f : DendriformHom D₁ D₂) (x : A) : f.toLinearMap x = f x :=
  rfl

/-- Pointwise evaluation of `DendriformHom.mk`. -/
@[simp, grind =]
theorem mk_apply (f : A →ₗ[R] B)
    (hprec : ∀ x y : A, f (D₁.prec x y) = D₂.prec (f x) (f y))
    (hsucc : ∀ x y : A, f (D₁.succ x y) = D₂.succ (f x) (f y)) (x : A) :
    (DendriformHom.mk f hprec hsucc) x = f x :=
  rfl

/-- Preservation of `prec` by a dendriform homomorphism. -/
@[simp, grind =]
theorem map_prec (f : DendriformHom D₁ D₂) (x y : A) :
    f (D₁.prec x y) = D₂.prec (f x) (f y) :=
  f.map_prec' x y

/-- Preservation of `succ` by a dendriform homomorphism. -/
@[simp, grind =]
theorem map_succ (f : DendriformHom D₁ D₂) (x y : A) :
    f (D₁.succ x y) = D₂.succ (f x) (f y) :=
  f.map_succ' x y

/-- Every dendriform homomorphism preserves the total associative multiplication `totalMul`. -/
@[grind =]
theorem map_totalMul (f : DendriformHom D₁ D₂) (x y : A) :
    f (D₁.totalMul x y) = D₂.totalMul (f x) (f y) := by
  rw [DendriformAlgebra.totalMul_apply, map_add, map_prec, map_succ,
    DendriformAlgebra.totalMul_apply]

/-- The underlying $R$-linear map of a `DendriformHom` satisfies `IsDendriformHom`. -/
theorem isDendriformHom (f : DendriformHom D₁ D₂) :
    IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f.toLinearMap :=
  ⟨f.map_prec, f.map_succ⟩

/-- Bundles an $R$-linear map satisfying `IsDendriformHom` as a `DendriformHom`. -/
@[expose]
def ofIsDendriformHom (f : A →ₗ[R] B)
    (hf : IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f) : DendriformHom D₁ D₂ where
  toLinearMap := f
  map_prec' := hf.1
  map_succ' := hf.2

/-- Unfolding equality for `DendriformHom.ofIsDendriformHom`. -/
theorem ofIsDendriformHom_def (f : A →ₗ[R] B)
    (hf : IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f) :
    ofIsDendriformHom (D₁ := D₁) (D₂ := D₂) f hf = ⟨f, hf.1, hf.2⟩ :=
  rfl

/-- Pointwise evaluation of `DendriformHom.ofIsDendriformHom`. -/
@[simp, grind =]
theorem ofIsDendriformHom_apply (f : A →ₗ[R] B)
    (hf : IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f) (x : A) :
    ofIsDendriformHom (D₁ := D₁) (D₂ := D₂) f hf x = f x :=
  rfl

/-- The underlying linear map of `ofIsDendriformHom f hf` is `f`. -/
@[simp, grind =]
theorem toLinearMap_ofIsDendriformHom (f : A →ₗ[R] B)
    (hf : IsDendriformHom D₁.prec D₁.succ D₂.prec D₂.succ f) :
    (ofIsDendriformHom (D₁ := D₁) (D₂ := D₂) f hf).toLinearMap = f :=
  rfl

/-- Zero dendriform homomorphism sending every element to $0$. -/
instance instZero : Zero (DendriformHom D₁ D₂) where
  zero := ofIsDendriformHom 0 (isDendriformHom_zero D₁.prec D₁.succ D₂.prec D₂.succ)

/-- Default inhabited instance on `DendriformHom D₁ D₂` given by the zero morphism. -/
instance instInhabited : Inhabited (DendriformHom D₁ D₂) where
  default := 0

/-- The zero dendriform homomorphism maps every element to `0`. -/
@[simp, grind =]
theorem zero_apply (x : A) : (0 : DendriformHom D₁ D₂) x = 0 :=
  rfl

/-- The underlying linear map of the zero dendriform homomorphism is `0`. -/
@[simp, grind =]
theorem toLinearMap_zero : (0 : DendriformHom D₁ D₂).toLinearMap = 0 :=
  rfl

variable (D₁) in
/-- Identity dendriform homomorphism on $D_1$. -/
@[expose]
def id : DendriformHom D₁ D₁ :=
  ofIsDendriformHom LinearMap.id (isDendriformHom_id D₁.prec D₁.succ)

/-- Unfolding equality for `DendriformHom.id`. -/
theorem id_def :
    id D₁ = ofIsDendriformHom LinearMap.id (isDendriformHom_id D₁.prec D₁.succ) :=
  rfl

/-- The identity dendriform homomorphism acts as the identity function. -/
@[simp, grind =]
theorem id_apply (x : A) : id D₁ x = x :=
  rfl

/-- The underlying linear map of `DendriformHom.id` is `LinearMap.id`. -/
@[simp, grind =]
theorem toLinearMap_id : (id D₁).toLinearMap = LinearMap.id :=
  rfl

/-- Composition of dendriform homomorphisms. -/
@[expose]
def comp (g : DendriformHom D₂ D₃) (f : DendriformHom D₁ D₂) : DendriformHom D₁ D₃ :=
  ofIsDendriformHom (g.toLinearMap.comp f.toLinearMap) (g.isDendriformHom.comp f.isDendriformHom)

/-- Unfolding equality for `DendriformHom.comp`. -/
theorem comp_def (g : DendriformHom D₂ D₃) (f : DendriformHom D₁ D₂) :
    g.comp f = ofIsDendriformHom (g.toLinearMap.comp f.toLinearMap)
      (g.isDendriformHom.comp f.isDendriformHom) :=
  rfl

/-- Pointwise evaluation of `g.comp f`. -/
@[simp, grind =]
theorem comp_apply (g : DendriformHom D₂ D₃) (f : DendriformHom D₁ D₂) (x : A) :
    g.comp f x = g (f x) :=
  rfl

/-- Underlying linear map of `g.comp f`. -/
@[simp, grind =]
theorem toLinearMap_comp (g : DendriformHom D₂ D₃) (f : DendriformHom D₁ D₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- Associativity of composition of dendriform homomorphisms. -/
theorem comp_assoc {E : Type*} [AddCommMonoid E] [Module R E] {D₄ : DendriformAlgebra R E}
    (h : DendriformHom D₃ D₄) (g : DendriformHom D₂ D₃) (f : DendriformHom D₁ D₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity law for composition of dendriform homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : DendriformHom D₁ D₂) : (id D₂).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for composition of dendriform homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : DendriformHom D₁ D₂) : f.comp (id D₁) = f :=
  ext fun _ ↦ rfl

end DendriformHom

end DendriformSemiring

section DendriformAssocRing

variable {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]

namespace DendriformAlgebra.Assoc

variable {D : DendriformAlgebra R A}

/-- Negation on `D.Assoc` inherited from an additive group $A$. -/
instance instNeg : Neg D.Assoc := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `D.Assoc` inherited from an additive group $A$. -/
instance instSub : Sub D.Assoc := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- `val` preserves negation in `D.Assoc`. -/
@[simp, grind =]
theorem neg_val (x : D.Assoc) : (-x).val = -x.val :=
  rfl

/-- `val` preserves subtraction in `D.Assoc`. -/
@[simp, grind =]
theorem sub_val (x y : D.Assoc) : (x - y).val = x.val - y.val :=
  rfl

/-- Additive commutative group structure on `D.Assoc` when $A$ is an additive commutative group. -/
instance instAddCommGroup : AddCommGroup D.Assoc :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Associative non-unital ring structure on `D.Assoc` when $A$ is an additive commutative group. -/
instance instNonUnitalRing : NonUnitalRing D.Assoc where
  __ := instAddCommGroup
  __ := instNonUnitalSemiring

end DendriformAlgebra.Assoc

end DendriformAssocRing

/-! ### 2. Left pre-Lie and Lie algebra bridge -/

section DendriformPreLie

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

namespace DendriformAlgebra

/-- The left pre-Lie product $x \triangleright y = x \succ y - y \prec x$ associated to a
dendriform algebra $D$ over a commutative ring $R$. -/
@[expose]
def preLie (D : DendriformAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  D.succ - D.prec.flip

/-- Unfolding equality for `DendriformAlgebra.preLie`. -/
theorem preLie_def (D : DendriformAlgebra R A) :
    D.preLie = D.succ - D.prec.flip :=
  rfl

/-- Pointwise evaluation of `D.preLie`. -/
@[simp, grind =]
theorem preLie_apply (D : DendriformAlgebra R A) (x y : A) :
    D.preLie x y = D.succ x y - D.prec y x :=
  rfl

/-- Left-symmetry of the associator of `D.preLie`: every dendriform algebra over a commutative ring
defines a left pre-Lie structure under $x \triangleright y = x \succ y - y \prec x$. -/
theorem preLie_assoc_symm (D : DendriformAlgebra R A) (x y z : A) :
    D.preLie (D.preLie x y) z - D.preLie x (D.preLie y z) =
      D.preLie (D.preLie y x) z - D.preLie y (D.preLie x z) := by
  simp only [preLie_apply, map_sub, LinearMap.sub_apply]
  rw [D.succ_succ x y z, D.succ_succ y x z, D.prec_prec z y x, D.prec_prec z x y,
    D.prec_succ y z x, D.prec_succ x z y]
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Type wrapper equipping an $R$-module $A$ with the `LeftPreLieRing` and `LeftPreLieAlgebra R`
structures (and hence automatically `LieAdmissibleRing`, `LieRing`, and `LieAlgebra R` structures)
induced by `D.preLie`. -/
@[ext]
structure PreLie (D : DendriformAlgebra R A) where
  /-- Wraps an element of $A$ into `D.PreLie`. -/
  ofPreLie ::
  /-- Extracts the underlying element of $A$ from `D.PreLie`. -/
  val : A

namespace PreLie

variable {D : DendriformAlgebra R A}

/-- Wrapping `x.val` recovers `x`. -/
@[simp, grind =]
theorem ofPreLie_val (x : D.PreLie) : ofPreLie x.val = x :=
  rfl

/-- Injectivity of `PreLie.val`. -/
theorem val_injective : Function.Injective (val : D.PreLie → A) :=
  fun _ _ ↦ PreLie.ext

/-- Zero element of `D.PreLie`. -/
instance instZero : Zero D.PreLie := ⟨⟨0⟩⟩

/-- Inhabited instance on `D.PreLie` given by zero. -/
instance instInhabited : Inhabited D.PreLie := ⟨0⟩

/-- Addition on `D.PreLie` inherited from $A$. -/
instance instAdd : Add D.PreLie := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `D.PreLie` inherited from $A$. -/
instance instNeg : Neg D.PreLie := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `D.PreLie` inherited from $A$. -/
instance instSub : Sub D.PreLie := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `D.PreLie` inherited from $A$. -/
instance instSMul {S : Type*} [SMul S A] : SMul S D.PreLie := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Multiplication on `D.PreLie` given by the left pre-Lie product `D.preLie`. -/
instance instMul : Mul D.PreLie := ⟨fun x y ↦ ⟨D.preLie x.val y.val⟩⟩

/-- `val` sends `0` in `D.PreLie` to `0` in `A`. -/
@[simp, grind =]
theorem zero_val : (0 : D.PreLie).val = 0 :=
  rfl

/-- `val` preserves addition in `D.PreLie`. -/
@[simp, grind =]
theorem add_val (x y : D.PreLie) : (x + y).val = x.val + y.val :=
  rfl

/-- `val` preserves negation in `D.PreLie`. -/
@[simp, grind =]
theorem neg_val (x : D.PreLie) : (-x).val = -x.val :=
  rfl

/-- `val` preserves subtraction in `D.PreLie`. -/
@[simp, grind =]
theorem sub_val (x y : D.PreLie) : (x - y).val = x.val - y.val :=
  rfl

/-- `val` preserves scalar multiplication in `D.PreLie`. -/
@[simp, grind =]
theorem smul_val {S : Type*} [SMul S A] (s : S) (x : D.PreLie) : (s • x).val = s • x.val :=
  rfl

/-- `val` evaluates multiplication in `D.PreLie` as `D.preLie`. -/
@[simp, grind =]
theorem mul_val (x y : D.PreLie) : (x * y : D.PreLie).val = D.preLie x.val y.val :=
  rfl

/-- Additive commutative group structure on `D.PreLie`. -/
instance instAddCommGroup : AddCommGroup D.PreLie :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Non-unital non-associative ring structure on `D.PreLie` with product `D.preLie`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing D.PreLie where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib x y z := PreLie.ext (map_add (D.preLie x.val) y.val z.val)
  right_distrib x y z := PreLie.ext (D.preLie.map_add₂ x.val y.val z.val)
  zero_mul x := PreLie.ext (D.preLie.map_zero₂ x.val)
  mul_zero x := PreLie.ext (map_zero (D.preLie x.val))

/-- Mathlib `LeftPreLieRing` instance on `D.PreLie`; automatically synthesizes `LieAdmissibleRing`
and `LieRing` via Mathlib's pre-Lie hierarchy. -/
instance instLeftPreLieRing : LeftPreLieRing D.PreLie where
  assoc_symm' x y z := PreLie.ext <| by
    simp only [associator_apply, sub_val, mul_val]
    exact D.preLie_assoc_symm x.val y.val z.val

/-- $R$-module structure on `D.PreLie` inherited from $A$. -/
instance instModule : Module R D.PreLie where
  one_smul x := PreLie.ext (one_smul R x.val)
  mul_smul r s x := PreLie.ext (mul_smul r s x.val)
  smul_zero r := PreLie.ext (smul_zero r)
  smul_add r x y := PreLie.ext (smul_add r x.val y.val)
  add_smul r s x := PreLie.ext (add_smul r s x.val)
  zero_smul x := PreLie.ext (zero_smul R x.val)

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `D.PreLie`. -/
instance instIsScalarTower : IsScalarTower R D.PreLie D.PreLie where
  smul_assoc r x y := PreLie.ext (D.preLie.map_smul₂ r x.val y.val)

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `D.PreLie`. -/
instance instSMulCommClass : SMulCommClass R D.PreLie D.PreLie where
  smul_comm r x y := PreLie.ext ((D.preLie x.val).map_smul r y.val).symm

/-- Mathlib `LeftPreLieAlgebra R` instance on `D.PreLie`; automatically synthesizes
`LieAdmissibleAlgebra R` and `LieAlgebra R` via Mathlib's pre-Lie hierarchy. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra R D.PreLie where

/-- Operadic commutator compatibility: the Lie bracket induced by the pre-Lie commutator
$x \triangleright y - y \triangleright x$ coincides with the associative commutator
$x *_D y - y *_D x$ of `D.totalMul`. -/
@[simp, grind =]
theorem lie_val (x y : D.PreLie) :
    (⁅x, y⁆ : D.PreLie).val = D.totalMul x.val y.val - D.totalMul y.val x.val := by
  rw [Ring.lie_def, sub_val, mul_val, mul_val, preLie_apply, preLie_apply,
    totalMul_apply, totalMul_apply]
  abel

end PreLie

end DendriformAlgebra

end DendriformPreLie

/-! ### 3. Typeclass dendriform rings, modules, and bundled-typeclass bridges -/

section DendriformTypeclass

/-- A dendriform ring is an additive abelian group `D` equipped with bi-additive `prec` ($\prec$)
and `succ` ($\succ$) satisfying Loday's three dendriform identities. -/
class DendriformRing (D : Type*) extends AddCommGroup D where
  /-- Left dendriform operation $x \prec y$. -/
  prec : D → D → D
  /-- Right dendriform operation $x \succ y$. -/
  succ : D → D → D
  /-- Left additivity of `prec`. -/
  add_prec (x y z : D) : prec (x + y) z = prec x z + prec y z
  /-- Right additivity of `prec`. -/
  prec_add (x y z : D) : prec x (y + z) = prec x y + prec x z
  /-- Left additivity of `succ`. -/
  add_succ (x y z : D) : succ (x + y) z = succ x z + succ y z
  /-- Right additivity of `succ`. -/
  succ_add (x y z : D) : succ x (y + z) = succ x y + succ x z
  /-- First dendriform axiom: $(x \prec y) \prec z = x \prec (y \prec z + y \succ z)$. -/
  prec_prec (x y z : D) : prec (prec x y) z = prec x (prec y z + succ y z)
  /-- Second dendriform axiom: $(x \succ y) \prec z = x \succ (y \prec z)$. -/
  succ_prec (x y z : D) : prec (succ x y) z = succ x (prec y z)
  /-- Third dendriform axiom: $(x \prec y + x \succ y) \succ z = x \succ (y \succ z)$. -/
  add_succ_eq_succ_succ (x y z : D) : succ (prec x y + succ x y) z = succ x (succ y z)

/-- A dendriform algebra over $R$ is a dendriform ring `D` equipped with an $R$-module structure
for which `prec` and `succ` are $R$-bilinear. -/
class DendriformModule (R D : Type*) [CommRing R] [DendriformRing D] extends Module R D where
  /-- Left $R$-linearity of `DendriformRing.prec`. -/
  smul_prec (r : R) (x y : D) : DendriformRing.prec (r • x) y = r • DendriformRing.prec x y
  /-- Right $R$-linearity of `DendriformRing.prec`. -/
  prec_smul (r : R) (x y : D) : DendriformRing.prec x (r • y) = r • DendriformRing.prec x y
  /-- Left $R$-linearity of `DendriformRing.succ`. -/
  smul_succ (r : R) (x y : D) : DendriformRing.succ (r • x) y = r • DendriformRing.succ x y
  /-- Right $R$-linearity of `DendriformRing.succ`. -/
  succ_smul (r : R) (x y : D) : DendriformRing.succ x (r • y) = r • DendriformRing.succ x y

namespace DendriformRing

section Basic

variable {D : Type*} [DendriformRing D]

/-- Left dendriform multiplication `prec` with `0` on the left vanishes. -/
@[simp, grind =] theorem zero_prec (x : D) : prec 0 x = 0 :=
  (AddMonoidHom.mk' (fun y : D ↦ prec y x) fun y z ↦ add_prec y z x).map_zero

/-- Left dendriform multiplication `prec` with `0` on the right vanishes. -/
@[simp, grind =] theorem prec_zero (x : D) : prec x 0 = 0 :=
  (AddMonoidHom.mk' (prec x) (prec_add x)).map_zero

/-- Right dendriform multiplication `succ` with `0` on the left vanishes. -/
@[simp, grind =] theorem zero_succ (x : D) : succ 0 x = 0 :=
  (AddMonoidHom.mk' (fun y : D ↦ succ y x) fun y z ↦ add_succ y z x).map_zero

/-- Right dendriform multiplication `succ` with `0` on the right vanishes. -/
@[simp, grind =] theorem succ_zero (x : D) : succ x 0 = 0 :=
  (AddMonoidHom.mk' (succ x) (succ_add x)).map_zero

/-- Subtraction distributes over the left argument of `DendriformRing.prec`. -/
@[simp, grind =] theorem sub_prec (x y z : D) : prec (x - y) z = prec x z - prec y z :=
  eq_sub_of_add_eq (by rw [← add_prec, sub_add_cancel])

/-- Subtraction distributes over the right argument of `DendriformRing.prec`. -/
@[simp, grind =] theorem prec_sub (x y z : D) : prec x (y - z) = prec x y - prec x z :=
  eq_sub_of_add_eq (by rw [← prec_add, sub_add_cancel])

/-- Subtraction distributes over the left argument of `DendriformRing.succ`. -/
@[simp, grind =] theorem sub_succ (x y z : D) : succ (x - y) z = succ x z - succ y z :=
  eq_sub_of_add_eq (by rw [← add_succ, sub_add_cancel])

/-- Subtraction distributes over the right argument of `DendriformRing.succ`. -/
@[simp, grind =] theorem succ_sub (x y z : D) : succ x (y - z) = succ x y - succ x z :=
  eq_sub_of_add_eq (by rw [← succ_add, sub_add_cancel])

end Basic

/-- Views a `DendriformRing D` as a bundled `DendriformAlgebra ℤ D`. -/
@[expose]
def toDendriformAlgebraInt (D : Type*) [DendriformRing D] : DendriformAlgebra ℤ D where
  prec := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ (AddMonoidHom.mk' (prec x) (prec_add x)).toIntLinearMap
      map_zero' := by ext y; exact zero_prec y
      map_add' := fun x y ↦ by ext z; exact add_prec x y z }
  succ := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ (AddMonoidHom.mk' (succ x) (succ_add x)).toIntLinearMap
      map_zero' := by ext y; exact zero_succ y
      map_add' := fun x y ↦ by ext z; exact add_succ x y z }
  prec_prec' := prec_prec
  prec_succ' := succ_prec
  succ_succ' x y z := (add_succ_eq_succ_succ x y z).symm

/-- Pointwise evaluation of `(toDendriformAlgebraInt D).prec`. -/
@[simp, grind =]
theorem toDendriformAlgebraInt_prec_apply {D : Type*} [DendriformRing D] (x y : D) :
    (toDendriformAlgebraInt D).prec x y = prec x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebraInt D).succ`. -/
@[simp, grind =]
theorem toDendriformAlgebraInt_succ_apply {D : Type*} [DendriformRing D] (x y : D) :
    (toDendriformAlgebraInt D).succ x y = succ x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebraInt D).totalMul`. -/
@[simp, grind =]
theorem toDendriformAlgebraInt_totalMul_apply {D : Type*} [DendriformRing D] (x y : D) :
    (toDendriformAlgebraInt D).totalMul x y = prec x y + succ x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebraInt D).preLie`. -/
@[simp, grind =]
theorem toDendriformAlgebraInt_preLie_apply {D : Type*} [DendriformRing D] (x y : D) :
    (toDendriformAlgebraInt D).preLie x y = succ x y - prec y x :=
  rfl

end DendriformRing

namespace DendriformModule

/-- Bundles a `DendriformRing D` and `DendriformModule R D` structure into a
`DendriformAlgebra R D`. -/
@[expose]
def toDendriformAlgebra (R D : Type*) [CommRing R] [DendriformRing D] [DendriformModule R D] :
    DendriformAlgebra R D where
  prec := LinearMap.mk₂ R DendriformRing.prec DendriformRing.add_prec DendriformModule.smul_prec
    DendriformRing.prec_add DendriformModule.prec_smul
  succ := LinearMap.mk₂ R DendriformRing.succ DendriformRing.add_succ DendriformModule.smul_succ
    DendriformRing.succ_add DendriformModule.succ_smul
  prec_prec' := DendriformRing.prec_prec
  prec_succ' := DendriformRing.succ_prec
  succ_succ' x y z := (DendriformRing.add_succ_eq_succ_succ x y z).symm

/-- Pointwise evaluation of `(toDendriformAlgebra R D).prec`. -/
@[simp, grind =]
theorem toDendriformAlgebra_prec_apply {R D : Type*} [CommRing R] [DendriformRing D]
    [DendriformModule R D] (x y : D) :
    (toDendriformAlgebra R D).prec x y = DendriformRing.prec x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebra R D).succ`. -/
@[simp, grind =]
theorem toDendriformAlgebra_succ_apply {R D : Type*} [CommRing R] [DendriformRing D]
    [DendriformModule R D] (x y : D) :
    (toDendriformAlgebra R D).succ x y = DendriformRing.succ x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebra R D).totalMul`. -/
@[simp, grind =]
theorem toDendriformAlgebra_totalMul_apply {R D : Type*} [CommRing R] [DendriformRing D]
    [DendriformModule R D] (x y : D) :
    (toDendriformAlgebra R D).totalMul x y = DendriformRing.prec x y + DendriformRing.succ x y :=
  rfl

/-- Pointwise evaluation of `(toDendriformAlgebra R D).preLie`. -/
@[simp, grind =]
theorem toDendriformAlgebra_preLie_apply {R D : Type*} [CommRing R] [DendriformRing D]
    [DendriformModule R D] (x y : D) :
    (toDendriformAlgebra R D).preLie x y = DendriformRing.succ x y - DendriformRing.prec y x :=
  rfl

end DendriformModule

namespace DendriformAlgebra

/-- Extracts a `DendriformRing A` structure from a bundled `DendriformAlgebra R A` over an
additive commutative group $A$. -/
@[expose, instance_reducible]
def toDendriformRing {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
    (D : DendriformAlgebra R A) : DendriformRing A where
  toAddCommGroup := inferInstance
  prec x y := D.prec x y
  succ x y := D.succ x y
  add_prec x y z := D.prec.map_add₂ x y z
  prec_add x y z := map_add (D.prec x) y z
  add_succ x y z := D.succ.map_add₂ x y z
  succ_add x y z := map_add (D.succ x) y z
  prec_prec := D.prec_prec
  succ_prec := D.prec_succ
  add_succ_eq_succ_succ x y z := (D.succ_succ x y z).symm

/-- Projection of `prec` along `DendriformAlgebra.toDendriformRing`. -/
@[simp]
theorem toDendriformRing_prec {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
    (D : DendriformAlgebra R A) (x y : A) :
    D.toDendriformRing.prec x y = D.prec x y :=
  rfl

/-- Projection of `succ` along `DendriformAlgebra.toDendriformRing`. -/
@[simp]
theorem toDendriformRing_succ {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
    (D : DendriformAlgebra R A) (x y : A) :
    D.toDendriformRing.succ x y = D.succ x y :=
  rfl

end DendriformAlgebra

/-- Type synonym equipping a dendriform algebra `D` with its associative total product
`x ⋆ y = x ≺ y + x ≻ y`. -/
@[expose]
def DendriformTotal (D : Type*) : Type _ := D

namespace DendriformTotal

/-- Canonical equivalence between `D` and `DendriformTotal D`. -/
@[expose]
def ofTotal {D : Type*} : D ≃ DendriformTotal D := Equiv.refl D

section Ring
variable {D : Type*} [DendriformRing D]

/-- Additive group structure on `DendriformTotal D` inherited from `D`. -/
instance instAddCommGroup : AddCommGroup (DendriformTotal D) := inferInstanceAs (AddCommGroup D)

/-- Total dendriform product `x * y = x ≺ y + x ≻ y`. -/
instance instMul : Mul (DendriformTotal D) where
  mul x y := ofTotal (DendriformRing.prec (ofTotal.symm x) (ofTotal.symm y) +
    DendriformRing.succ (ofTotal.symm x) (ofTotal.symm y))

/-- The equivalence `ofTotal.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : ofTotal.symm (0 : DendriformTotal D) = 0 := rfl

/-- The equivalence `ofTotal.symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : DendriformTotal D) :
    ofTotal.symm (x + y) = ofTotal.symm x + ofTotal.symm y := rfl

/-- The equivalence `ofTotal.symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : DendriformTotal D) :
    ofTotal.symm (x - y) = ofTotal.symm x - ofTotal.symm y := rfl

/-- Formula for the total dendriform product under `ofTotal.symm`. -/
@[simp, grind =] theorem symm_mul (x y : DendriformTotal D) :
    ofTotal.symm (x * y) = DendriformRing.prec (ofTotal.symm x) (ofTotal.symm y) +
      DendriformRing.succ (ofTotal.symm x) (ofTotal.symm y) := rfl

/-- The total product `x ⋆ y = x ≺ y + x ≻ y` equips `DendriformTotal D` with a `NonUnitalRing`
structure. -/
instance instNonUnitalRing : NonUnitalRing (DendriformTotal D) where
  left_distrib x y z := ofTotal.symm.injective <| by
    simp only [symm_mul, symm_add, DendriformRing.prec_add, DendriformRing.succ_add]; abel
  right_distrib x y z := ofTotal.symm.injective <| by
    simp only [symm_mul, symm_add, DendriformRing.add_prec, DendriformRing.add_succ]; abel
  zero_mul x := ofTotal.symm.injective <| by simp
  mul_zero x := ofTotal.symm.injective <| by simp
  mul_assoc x y z := ofTotal.symm.injective <| by
    simp only [symm_mul]
    exact (DendriformRing.toDendriformAlgebraInt D).totalMul_assoc
      (ofTotal.symm x) (ofTotal.symm y) (ofTotal.symm z)

variable {R : Type*} [CommRing R] [DendriformModule R D]

/-- `R`-module structure on `DendriformTotal D` inherited from `D`. -/
instance instModule : Module R (DendriformTotal D) := inferInstanceAs (Module R D)

/-- The equivalence `ofTotal.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : DendriformTotal D) :
    ofTotal.symm (r • x) = r • ofTotal.symm x := rfl

/-- Left scalar-multiplication compatibility for `DendriformTotal D`. -/
instance instIsScalarTower : IsScalarTower R (DendriformTotal D) (DendriformTotal D) :=
  ⟨fun r x y ↦ ofTotal.symm.injective <| by
    simp [DendriformModule.smul_prec, DendriformModule.smul_succ, smul_add]⟩

/-- Right scalar-multiplication compatibility for `DendriformTotal D`. -/
instance instSMulCommClass : SMulCommClass R (DendriformTotal D) (DendriformTotal D) :=
  ⟨fun r x y ↦ ofTotal.symm.injective <| by
    simp [DendriformModule.prec_smul, DendriformModule.succ_smul, smul_add]⟩
end Ring
end DendriformTotal

/-- Type synonym equipping a dendriform algebra `D` with its induced left pre-Lie product
`x ▷ y = x ≻ y - y ≺ x`. -/
@[expose]
def DendriformPreLie (D : Type*) : Type _ := D

namespace DendriformPreLie

/-- Canonical equivalence between `D` and `DendriformPreLie D`. -/
@[expose]
def ofPreLie {D : Type*} : D ≃ DendriformPreLie D := Equiv.refl D

section Ring
variable {D : Type*} [DendriformRing D]

/-- Additive group structure on `DendriformPreLie D` inherited from `D`. -/
instance instAddCommGroup : AddCommGroup (DendriformPreLie D) := inferInstanceAs (AddCommGroup D)

/-- Induced pre-Lie product `x * y = x ≻ y - y ≺ x` on `DendriformPreLie D`. -/
instance instMul : Mul (DendriformPreLie D) where
  mul x y := ofPreLie (DendriformRing.succ (ofPreLie.symm x) (ofPreLie.symm y) -
    DendriformRing.prec (ofPreLie.symm y) (ofPreLie.symm x))

/-- The equivalence `ofPreLie.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : ofPreLie.symm (0 : DendriformPreLie D) = 0 := rfl

/-- The equivalence `ofPreLie.symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : DendriformPreLie D) :
    ofPreLie.symm (x + y) = ofPreLie.symm x + ofPreLie.symm y := rfl

/-- The equivalence `ofPreLie.symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : DendriformPreLie D) :
    ofPreLie.symm (x - y) = ofPreLie.symm x - ofPreLie.symm y := rfl

/-- Formula for the induced pre-Lie product under `ofPreLie.symm`. -/
@[simp, grind =] theorem symm_mul (x y : DendriformPreLie D) :
    ofPreLie.symm (x * y) = DendriformRing.succ (ofPreLie.symm x) (ofPreLie.symm y) -
      DendriformRing.prec (ofPreLie.symm y) (ofPreLie.symm x) := rfl

/-- In every dendriform ring `D`, `x ▷ y = x ≻ y - y ≺ x` equips `DendriformPreLie D` with a
`LeftPreLieRing` structure. -/
instance instLeftPreLieRing : LeftPreLieRing (DendriformPreLie D) where
  left_distrib x y z := ofPreLie.symm.injective <| by
    simp only [symm_mul, symm_add, DendriformRing.succ_add, DendriformRing.add_prec]; abel
  right_distrib x y z := ofPreLie.symm.injective <| by
    simp only [symm_mul, symm_add, DendriformRing.add_succ, DendriformRing.prec_add]; abel
  zero_mul x := ofPreLie.symm.injective <| by simp
  mul_zero x := ofPreLie.symm.injective <| by simp
  assoc_symm' x y z := ofPreLie.symm.injective <| by
    simp only [associator_apply, symm_sub, symm_mul]
    exact (DendriformRing.toDendriformAlgebraInt D).preLie_assoc_symm
      (ofPreLie.symm x) (ofPreLie.symm y) (ofPreLie.symm z)

/-- Agreement of the total associative commutator and induced pre-Lie commutator on `D`. -/
theorem commutator_eq (x y : D) :
    DendriformTotal.ofTotal.symm
        (DendriformTotal.ofTotal x * DendriformTotal.ofTotal y -
          DendriformTotal.ofTotal y * DendriformTotal.ofTotal x) =
      ofPreLie.symm (ofPreLie x * ofPreLie y - ofPreLie y * ofPreLie x) := by
  simp only [DendriformTotal.symm_sub, DendriformTotal.symm_mul, symm_sub, symm_mul,
    Equiv.symm_apply_apply]; abel

variable {R : Type*} [CommRing R] [DendriformModule R D]

/-- `R`-module structure on `DendriformPreLie D` inherited from `D`. -/
instance instModule : Module R (DendriformPreLie D) := inferInstanceAs (Module R D)

/-- The equivalence `ofPreLie.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : DendriformPreLie D) :
    ofPreLie.symm (r • x) = r • ofPreLie.symm x := rfl

/-- Every dendriform `R`-algebra `D` induces a `LeftPreLieAlgebra R` on `DendriformPreLie D`. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra R (DendriformPreLie D) where
  smul_assoc r x y := ofPreLie.symm.injective <| by
    simp [DendriformModule.smul_succ, DendriformModule.prec_smul, smul_sub]
  smul_comm r x y := ofPreLie.symm.injective <| by
    simp [DendriformModule.succ_smul, DendriformModule.smul_prec, smul_sub]
end Ring
end DendriformPreLie

end DendriformTypeclass

/-! ### 4. Explicit realizations and counterexamples -/

namespace Prod

section CommRing

variable (R : Type*) [CommRing R]

/-- Left dendriform operation $x \prec y = x \pi_1(y) - x y = (0, -x_2 y_2)$ on $R \times R$
associated to the idempotent first-coordinate projection $\pi_1(x_1, x_2) = (x_1, 0)$. -/
@[expose]
def fstProjPrec : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ ((0 : R), -(x.2 * y.2)))
    (fun x₁ x₂ y ↦ Prod.ext (add_zero 0).symm
      (by change -((x₁.2 + x₂.2) * y.2) = -(x₁.2 * y.2) + -(x₂.2 * y.2); rw [add_mul]; abel))
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ Prod.ext (add_zero 0).symm
      (by change -(x.2 * (y₁.2 + y₂.2)) = -(x.2 * y₁.2) + -(x.2 * y₂.2); rw [mul_add]; abel))
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

/-- Unfolding equality for `Prod.fstProjPrec`. -/
theorem fstProjPrec_def :
    fstProjPrec R =
      LinearMap.mk₂ R (fun x y : R × R ↦ ((0 : R), -(x.2 * y.2)))
        (fun x₁ x₂ y ↦ Prod.ext (add_zero 0).symm
      (by change -((x₁.2 + x₂.2) * y.2) = -(x₁.2 * y.2) + -(x₂.2 * y.2); rw [add_mul]; abel))
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ Prod.ext (add_zero 0).symm
      (by change -(x.2 * (y₁.2 + y₂.2)) = -(x.2 * y₁.2) + -(x.2 * y₂.2); rw [mul_add]; abel))
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

/-- Pointwise evaluation of `Prod.fstProjPrec`. -/
@[simp, grind =]
theorem fstProjPrec_apply (x y : R × R) :
    fstProjPrec R x y = (0, -(x.2 * y.2)) :=
  rfl

/-- Right dendriform operation $x \succ y = \pi_1(x) y = (x_1 y_1, 0)$ on $R \times R$ associated
to the idempotent first-coordinate projection $\pi_1(x_1, x_2) = (x_1, 0)$. -/
@[expose]
def fstProjSucc : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

/-- Unfolding equality for `Prod.fstProjSucc`. -/
theorem fstProjSucc_def :
    fstProjSucc R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

/-- Pointwise evaluation of `Prod.fstProjSucc`. -/
@[simp, grind =]
theorem fstProjSucc_apply (x y : R × R) :
    fstProjSucc R x y = (x.1 * y.1, 0) :=
  rfl

/-- Rota–Baxter weight-$-1$ realization formula $x \prec y = x \cdot (y_1, 0) - x \cdot y$ on
$R \times R$. -/
theorem fstProjPrec_eq_mul_sub (x y : R × R) :
    fstProjPrec R x y = x * (y.1, 0) - x * y := by
  ext <;> simp

/-- Rota–Baxter weight-$-1$ realization formula $x \succ y = (x_1, 0) \cdot y$ on $R \times R$. -/
theorem fstProjSucc_eq_mul (x y : R × R) :
    fstProjSucc R x y = (x.1, 0) * y :=
  Prod.ext rfl (zero_mul y.2).symm

/-- `(Prod.fstProjPrec R, Prod.fstProjSucc R)` satisfies Loday's three dendriform identities. -/
theorem isDendriformPair_fstProj :
    IsDendriformPair (fstProjPrec R) (fstProjSucc R) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · refine Prod.ext rfl ?_
    change -(-(x.2 * y.2) * z.2) = -(x.2 * (-(y.2 * z.2) + 0))
    rw [add_zero, neg_mul, mul_neg, neg_neg, neg_neg, mul_assoc]
  · exact Prod.ext (mul_zero x.1).symm (by change -(0 * z.2) = 0; rw [zero_mul, neg_zero])
  · exact Prod.ext (by change x.1 * (y.1 * z.1) = (0 + x.1 * y.1) * z.1; rw [zero_add, mul_assoc])
      rfl

/-- Non-symmetric dendriform algebra structure on $R \times R$ induced by first-coordinate
projection. -/
@[expose]
def fstProjDendriformAlgebra : DendriformAlgebra R (R × R) :=
  DendriformAlgebra.ofIsDendriformPair (fstProjPrec R) (fstProjSucc R) (isDendriformPair_fstProj R)

/-- Unfolding equality for `Prod.fstProjDendriformAlgebra`. -/
theorem fstProjDendriformAlgebra_def :
    fstProjDendriformAlgebra R =
      DendriformAlgebra.ofIsDendriformPair (fstProjPrec R) (fstProjSucc R)
        (isDendriformPair_fstProj R) :=
  rfl

/-- Pointwise evaluation of `(fstProjDendriformAlgebra R).prec`. -/
@[simp, grind =]
theorem fstProjDendriformAlgebra_prec_apply (x y : R × R) :
    (fstProjDendriformAlgebra R).prec x y = (0, -(x.2 * y.2)) :=
  rfl

/-- Pointwise evaluation of `(fstProjDendriformAlgebra R).succ`. -/
@[simp, grind =]
theorem fstProjDendriformAlgebra_succ_apply (x y : R × R) :
    (fstProjDendriformAlgebra R).succ x y = (x.1 * y.1, 0) :=
  rfl

/-- Over a nontrivial commutative ring $R$, `Prod.fstProjSucc R` is nonzero at
$((1, 0), (1, 0))$. -/
theorem fstProjSucc_ne_zero [Nontrivial R] : fstProjSucc R ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (1, 0) (1, 0)).1) h
  simp only [fstProjSucc_apply, mul_one, LinearMap.zero_apply, Prod.fst_zero] at h1
  exact one_ne_zero h1

end CommRing

end Prod

section DendriformIntCounterexamples

/-- The pair `(LinearMap.mul ℤ ℤ, LinearMap.mul ℤ ℤ)` is not a dendriform pair on `ℤ`. -/
theorem not_isDendriformPair_int_mul :
    ¬ IsDendriformPair (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) := by
  intro h
  have h1 := h.1 1 1 1
  simp only [LinearMap.mul_apply'] at h1
  omega

end DendriformIntCounterexamples
