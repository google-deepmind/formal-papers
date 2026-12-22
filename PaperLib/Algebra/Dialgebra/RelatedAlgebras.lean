module

public import PaperLib.RingTheory.RotaBaxter.Tridendriform

/-!
# Hom-Dendriform, Hom-Zinbiel, and Dipterous Algebras

This module develops Hom-dendriform algebras, Hom-Zinbiel algebras, left and right dipterous
algebras, and left and right Hom-dipterous algebras over commutative semirings, establishing total
Hom-associativity, the canonical bijection between Hom-Zinbiel and symmetric Hom-dendriform
algebras, Donald Yau's endomorphism twists, and `[Nontrivial]` witnesses on $R \times R$ and
$\mathbb{Z}$.

## Main declarations

- `Dialgebra.IsHomDendriform`, `Dialgebra.HomDendriformAlgebra`,
  `Dialgebra.HomDendriformAlgebra.op`, `Dialgebra.HomDendriformAlgebra.opEquiv`,
  `Dialgebra.HomDendriformAlgebra.IsSymmetric`, `Dialgebra.HomDendriformAlgebra.IsMultiplicative`,
  `Dialgebra.HomDendriformAlgebra.totalMul`, `Dialgebra.HomDendriformAlgebra.totalMul_homAssoc`,
  `DendriformAlgebra.toHomDendriformAlgebra`, `DendriformAlgebra.yauTwist`:
  Hom-dendriform algebras, total Hom-associativity, and Yau twists.
- `Dialgebra.IsHomZinbiel`, `Dialgebra.HomZinbielAlgebra`, `ZinbielAlgebra.toHomZinbielAlgebra`,
  `ZinbielAlgebra.yauTwist`, `Dialgebra.HomZinbielAlgebra.prec_prec_homMap_comm`,
  `Dialgebra.HomZinbielAlgebra.toHomDendriformAlgebra`,
  `Dialgebra.HomDendriformAlgebra.IsSymmetric.toHomZinbielAlgebra`,
  `Dialgebra.HomZinbielAlgebra.equivSymmetricHomDendriform`,
  `Dialgebra.HomZinbielAlgebra.totalMul_comm`, `Dialgebra.HomZinbielAlgebra.totalMul_homAssoc`:
  Hom-Zinbiel and symmetric Hom-dendriform equivalence.
- `Dialgebra.IsLeftDipterous`, `Dialgebra.LeftDipterousAlgebra`, `Dialgebra.IsLeftDipterousHom`,
  `Dialgebra.IsRightDipterous`, `Dialgebra.RightDipterousAlgebra`, `Dialgebra.IsRightDipterousHom`,
  `Dialgebra.IsLeftHomDipterous`, `Dialgebra.LeftHomDipterousAlgebra`,
  `Dialgebra.IsRightHomDipterous`, `Dialgebra.RightHomDipterousAlgebra`,
  `Dialgebra.LeftDipterousAlgebra.yauTwist`, `Dialgebra.RightDipterousAlgebra.yauTwist`:
  dipterous and Hom-dipterous algebras and Yau twists.
- `Dialgebra.shearHomZinbielAlgebra`, `Dialgebra.exists_nontrivial_homZinbielAlgebra`,
  `Dialgebra.exists_nontrivial_homDendriformAlgebra`, `Dialgebra.not_isHomZinbiel_int_mul`,
  `Dialgebra.not_isHomDendriform_int_mul`: `[Nontrivial]` positive and negative witnesses.

All results in this module are proved under standard Lean axioms.

## References

* Ahmed Zahari, *Classification, $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex
  Hom-associative Dialgebras*, arXiv:2305.04041 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Hom-dendriform algebras and Yau twists -/

section HomDendriform

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

namespace Dialgebra

/-- Two $R$-bilinear operations `prec` ($\prec$) and `succ` ($\succ$) and an $R$-linear twisting map
`homMap` ($\alpha$) on $A$ satisfy the Hom-dendriform identities if:
1. $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y \prec z + y \succ z)$,
2. $(x \succ y) \prec \alpha(z) = \alpha(x) \succ (y \prec z)$,
3. $\alpha(x) \succ (y \succ z) = (x \prec y + x \succ y) \succ \alpha(z)$. -/
def IsHomDendriform (prec succ : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) : Prop :=
  (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
    (∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)) ∧
    ∀ x y z : A, succ (homMap x) (succ y z) = succ (prec x y + succ x y) (homMap z)

theorem isHomDendriform_def (prec succ : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) :
    IsHomDendriform prec succ homMap =
      ((∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)) ∧
        ∀ x y z : A, succ (homMap x) (succ y z) = succ (prec x y + succ x y) (homMap z)) := by rfl

lemma isHomDendriform_iff {prec succ : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A} :
    IsHomDendriform prec succ homMap ↔
      (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)) ∧
        ∀ x y z : A, succ (homMap x) (succ y z) = succ (prec x y + succ x y) (homMap z) := Iff.rfl

/-- Zero bilinear operations satisfy `IsHomDendriform` with respect to any twisting map. -/
theorem isHomDendriform_zero {homMap : A →ₗ[R] A} :
    IsHomDendriform (0 : A →ₗ[R] A →ₗ[R] A) 0 homMap :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Any pair of $R$-bilinear operations satisfies `IsHomDendriform` when `homMap = 0`. -/
theorem isHomDendriform_of_homMap_zero {prec succ : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A}
    (h : homMap = 0) : IsHomDendriform prec succ homMap := by
  subst h; refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;>
    simp only [LinearMap.zero_apply, map_zero]

/-- Opposite duality for Hom-dendriform triples: `(succ.flip, prec.flip, homMap)`. -/
theorem IsHomDendriform.op {prec succ : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A}
    (h : IsHomDendriform prec succ homMap) : IsHomDendriform succ.flip prec.flip homMap :=
  ⟨fun x y z ↦ by simpa only [LinearMap.flip_apply, add_comm] using h.2.2 z y x,
    fun x y z ↦ by simpa only [LinearMap.flip_apply] using (h.2.1 z y x).symm,
    fun x y z ↦ by simpa only [LinearMap.flip_apply, add_comm] using h.1 z y x⟩

variable (R A) in
/-- A Hom-dendriform algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure HomDendriformAlgebra where
  /-- The left Hom-dendriform operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The right Hom-dendriform operation $\succ : A \to_R A \to_R A$. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- The $R$-linear twisting map $\alpha : A \to_R A$. -/
  homMap : A →ₗ[R] A
  /-- Identity $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y \prec z + y \succ z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)
  /-- Identity $(x \succ y) \prec \alpha(z) = \alpha(x) \succ (y \prec z)$. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)
  /-- Identity $\alpha(x) \succ (y \succ z) = (x \prec y + x \succ y) \succ \alpha(z)$. -/
  succ_succ' : ∀ x y z : A, succ (homMap x) (succ y z) = succ (prec x y + succ x y) (homMap z)

namespace HomDendriformAlgebra

/-- First identity $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y \prec z + y \succ z)$. -/
theorem prec_prec (D : HomDendriformAlgebra R A) (x y z : A) :
    D.prec (D.prec x y) (D.homMap z) = D.prec (D.homMap x) (D.prec y z + D.succ y z) :=
  D.prec_prec' x y z

/-- Second identity $(x \succ y) \prec \alpha(z) = \alpha(x) \succ (y \prec z)$. -/
theorem prec_succ (D : HomDendriformAlgebra R A) (x y z : A) :
    D.prec (D.succ x y) (D.homMap z) = D.succ (D.homMap x) (D.prec y z) := D.prec_succ' x y z

/-- Third identity $\alpha(x) \succ (y \succ z) = (x \prec y + x \succ y) \succ \alpha(z)$. -/
theorem succ_succ (D : HomDendriformAlgebra R A) (x y z : A) :
    D.succ (D.homMap x) (D.succ y z) = D.succ (D.prec x y + D.succ x y) (D.homMap z) :=
  D.succ_succ' x y z

/-- The underlying operations of a `HomDendriformAlgebra` satisfy `IsHomDendriform`. -/
theorem isHomDendriform (D : HomDendriformAlgebra R A) : IsHomDendriform D.prec D.succ D.homMap :=
  ⟨D.prec_prec', D.prec_succ', D.succ_succ'⟩

/-- Trivial Hom-dendriform algebra structure on $A$ with $\prec = 0$, $\succ = 0$, $\alpha = 0$. -/
def zero : HomDendriformAlgebra R A :=
  ⟨0, 0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem zero_def :
    (zero : HomDendriformAlgebra R A) =
      ⟨0, 0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ := by rfl

/-- Zero instance on `HomDendriformAlgebra R A`. -/
instance instZero : Zero (HomDendriformAlgebra R A) := ⟨zero⟩

/-- Default inhabited instance on `HomDendriformAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (HomDendriformAlgebra R A) := ⟨0⟩

@[simp, grind =] theorem zero_eq_zero : (zero : HomDendriformAlgebra R A) = 0 := by rfl

@[simp, grind =] theorem zero_prec : (0 : HomDendriformAlgebra R A).prec = 0 := by rfl

@[simp, grind =] theorem zero_succ : (0 : HomDendriformAlgebra R A).succ = 0 := by rfl

@[simp, grind =] theorem zero_homMap : (0 : HomDendriformAlgebra R A).homMap = 0 := by rfl

/-- The opposite Hom-dendriform algebra $D^{\mathrm{op}}$ with $x \prec^{\mathrm{op}} y =
y \succ x$, $x \succ^{\mathrm{op}} y = y \prec x$, and unchanged twisting map $\alpha$. -/
def op (D : HomDendriformAlgebra R A) : HomDendriformAlgebra R A :=
  ⟨D.succ.flip, D.prec.flip, D.homMap, (isHomDendriform_iff.mp D.isHomDendriform.op).1,
    (isHomDendriform_iff.mp D.isHomDendriform.op).2.1,
    (isHomDendriform_iff.mp D.isHomDendriform.op).2.2⟩

theorem op_def (D : HomDendriformAlgebra R A) :
    D.op = ⟨D.succ.flip, D.prec.flip, D.homMap, (isHomDendriform_iff.mp D.isHomDendriform.op).1,
      (isHomDendriform_iff.mp D.isHomDendriform.op).2.1,
      (isHomDendriform_iff.mp D.isHomDendriform.op).2.2⟩ := by rfl

theorem op_prec (D : HomDendriformAlgebra R A) : D.op.prec = D.succ.flip := by rfl

theorem op_succ (D : HomDendriformAlgebra R A) : D.op.succ = D.prec.flip := by rfl

@[simp, grind =] theorem op_prec_apply (D : HomDendriformAlgebra R A) (x y : A) :
    D.op.prec x y = D.succ y x := by rfl

@[simp, grind =] theorem op_succ_apply (D : HomDendriformAlgebra R A) (x y : A) :
    D.op.succ x y = D.prec y x := by rfl

@[simp, grind =] theorem op_homMap (D : HomDendriformAlgebra R A) :
    D.op.homMap = D.homMap := by rfl

@[simp, grind =] theorem op_op (D : HomDendriformAlgebra R A) : D.op.op = D :=
  HomDendriformAlgebra.ext (by ext x y; rfl) (by ext x y; rfl) (by rfl)

/-- Involutive equivalence sending each Hom-dendriform algebra on $A$ to its opposite. -/
def opEquiv : HomDendriformAlgebra R A ≃ HomDendriformAlgebra R A := ⟨op, op, op_op, op_op⟩

theorem opEquiv_def :
    (opEquiv : HomDendriformAlgebra R A ≃ HomDendriformAlgebra R A) =
      ⟨op, op, op_op, op_op⟩ := by rfl

@[simp, grind =] theorem opEquiv_apply (D : HomDendriformAlgebra R A) :
    opEquiv D = D.op := by rfl

@[simp, grind =] theorem opEquiv_symm :
    (opEquiv : HomDendriformAlgebra R A ≃ HomDendriformAlgebra R A).symm = opEquiv := by rfl

/-- A Hom-dendriform algebra $D$ is symmetric if $x \prec y = y \succ x$ for all $x, y \in A$. -/
def IsSymmetric (D : HomDendriformAlgebra R A) : Prop := ∀ x y : A, D.prec x y = D.succ y x

theorem isSymmetric_def (D : HomDendriformAlgebra R A) :
    D.IsSymmetric = ∀ x y : A, D.prec x y = D.succ y x := by rfl

theorem isSymmetric_iff {D : HomDendriformAlgebra R A} :
    D.IsSymmetric ↔ ∀ x y : A, D.prec x y = D.succ y x := Iff.rfl

/-- A Hom-dendriform algebra $D$ is multiplicative if $\alpha$ preserves $\prec$ and $\succ$. -/
def IsMultiplicative (D : HomDendriformAlgebra R A) : Prop :=
  (∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
    ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y)

theorem isMultiplicative_def (D : HomDendriformAlgebra R A) :
    D.IsMultiplicative =
      ((∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y)) := by rfl

theorem isMultiplicative_iff {D : HomDendriformAlgebra R A} :
    D.IsMultiplicative ↔
      (∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y) := Iff.rfl

/-- Total multiplication $x *_D y = x \prec y + x \succ y$ of a Hom-dendriform algebra $D$. -/
def totalMul (D : HomDendriformAlgebra R A) : A →ₗ[R] A →ₗ[R] A := D.prec + D.succ

theorem totalMul_def (D : HomDendriformAlgebra R A) : D.totalMul = D.prec + D.succ := by rfl

@[simp, grind =] theorem totalMul_apply (D : HomDendriformAlgebra R A) (x y : A) :
    D.totalMul x y = D.prec x y + D.succ x y := by rfl

/-- Total Hom-associativity $(x *_D y) *_D \alpha(z) = \alpha(x) *_D (y *_D z)$ of `D.totalMul`. -/
theorem totalMul_homAssoc (D : HomDendriformAlgebra R A) (x y z : A) :
    D.totalMul (D.totalMul x y) (D.homMap z) = D.totalMul (D.homMap x) (D.totalMul y z) := by
  simp only [totalMul_apply]
  rw [D.prec.map_add₂, D.prec_prec x y z, D.prec_succ x y z, ← D.succ_succ x y z, map_add, map_add]
  abel

end HomDendriformAlgebra

end Dialgebra

namespace DendriformAlgebra

open Dialgebra

/-- Untwisted embedding of a dendriform algebra with $\alpha = \mathrm{id}_A$. -/
def toHomDendriformAlgebra (D : DendriformAlgebra R A) : HomDendriformAlgebra R A :=
  ⟨D.prec, D.succ, LinearMap.id, D.prec_prec, D.prec_succ, D.succ_succ⟩

theorem toHomDendriformAlgebra_def (D : DendriformAlgebra R A) :
    D.toHomDendriformAlgebra =
      ⟨D.prec, D.succ, LinearMap.id, D.prec_prec, D.prec_succ, D.succ_succ⟩ := by rfl

theorem toHomDendriformAlgebra_prec (D : DendriformAlgebra R A) :
    D.toHomDendriformAlgebra.prec = D.prec := by rfl

theorem toHomDendriformAlgebra_succ (D : DendriformAlgebra R A) :
    D.toHomDendriformAlgebra.succ = D.succ := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_prec_apply (D : DendriformAlgebra R A) (x y : A) :
    D.toHomDendriformAlgebra.prec x y = D.prec x y := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_succ_apply (D : DendriformAlgebra R A) (x y : A) :
    D.toHomDendriformAlgebra.succ x y = D.succ x y := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_homMap (D : DendriformAlgebra R A) :
    D.toHomDendriformAlgebra.homMap = LinearMap.id := by rfl

/-- Donald Yau's twist of a dendriform algebra $D$ along a dendriform endomorphism $\alpha$. -/
def yauTwist (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) : HomDendriformAlgebra R A where
  prec := D.prec.compr₂ α
  succ := D.succ.compr₂ α
  homMap := α
  prec_prec' x y z := by
    rcases isDendriformHom_iff.mp hα with ⟨hp, _⟩; simp only [LinearMap.compr₂_apply]
    rw [← hp (D.prec x y) z, ← map_add, ← hp x (D.prec y z + D.succ y z), D.prec_prec]
  prec_succ' x y z := by
    rcases isDendriformHom_iff.mp hα with ⟨hp, hs⟩; simp only [LinearMap.compr₂_apply]
    rw [← hp (D.succ x y) z, ← hs x (D.prec y z), D.prec_succ]
  succ_succ' x y z := by
    rcases isDendriformHom_iff.mp hα with ⟨_, hs⟩; simp only [LinearMap.compr₂_apply]
    rw [← hs x (D.succ y z), ← map_add, ← hs (D.prec x y + D.succ x y) z, D.succ_succ]

theorem yauTwist_prec (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) :
    (D.yauTwist α hα).prec = D.prec.compr₂ α := by rfl

theorem yauTwist_succ (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) :
    (D.yauTwist α hα).succ = D.succ.compr₂ α := by rfl

@[simp, grind =] theorem yauTwist_prec_apply (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) (x y : A) :
    (D.yauTwist α hα).prec x y = α (D.prec x y) := by rfl

@[simp, grind =] theorem yauTwist_succ_apply (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) (x y : A) :
    (D.yauTwist α hα).succ x y = α (D.succ x y) := by rfl

@[simp, grind =] theorem yauTwist_homMap (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) : (D.yauTwist α hα).homMap = α := by rfl

/-- Yau's twist of a dendriform algebra by a dendriform endomorphism is multiplicative. -/
theorem isMultiplicative_yauTwist (D : DendriformAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsDendriformHom D.prec D.succ D.prec D.succ α) : (D.yauTwist α hα).IsMultiplicative := by
  rcases isDendriformHom_iff.mp hα with ⟨hp, hs⟩
  exact ⟨fun x y ↦ congrArg α (hp x y), fun x y ↦ congrArg α (hs x y)⟩

end DendriformAlgebra

end HomDendriform

/-! ### 2. Hom-Zinbiel algebras and equivalence with symmetric Hom-dendriform algebras -/

section HomZinbiel

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

namespace Dialgebra

/-- An $R$-bilinear operation `prec` ($\circ$) and an $R$-linear map `homMap` ($\alpha$) on $A$
satisfy the Hom-Zinbiel identity if $(x \circ y) \circ \alpha(z) = \alpha(x) \circ (y \circ z) +
\alpha(x) \circ (z \circ y)$. -/
def IsHomZinbiel (prec : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) : Prop :=
  ∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z) + prec (homMap x) (prec z y)

theorem isHomZinbiel_def (prec : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) :
    IsHomZinbiel prec homMap =
      ∀ x y z : A,
        prec (prec x y) (homMap z) =
          prec (homMap x) (prec y z) + prec (homMap x) (prec z y) := by rfl

lemma isHomZinbiel_iff {prec : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A} :
    IsHomZinbiel prec homMap ↔
      ∀ x y z : A,
        prec (prec x y) (homMap z) = prec (homMap x) (prec y z) + prec (homMap x) (prec z y) :=
  Iff.rfl

/-- The zero bilinear operation satisfies `IsHomZinbiel` with respect to any twisting map. -/
theorem isHomZinbiel_zero {homMap : A →ₗ[R] A} : IsHomZinbiel (0 : A →ₗ[R] A →ₗ[R] A) homMap :=
  fun _ _ _ ↦ (add_zero 0).symm

/-- Any $R$-bilinear operation satisfies `IsHomZinbiel` when `homMap = 0`. -/
theorem isHomZinbiel_of_homMap_zero {prec : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A}
    (h : homMap = 0) : IsHomZinbiel prec homMap := by
  subst h; intro _ _ _; simp only [LinearMap.zero_apply, map_zero, add_zero]

variable (R A) in
/-- A Hom-Zinbiel algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure HomZinbielAlgebra where
  /-- The Hom-Zinbiel binary operation $\circ : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The $R$-linear twisting map $\alpha : A \to_R A$. -/
  homMap : A →ₗ[R] A
  /-- Identity $(x \circ y) \circ \alpha(z) = \alpha(x) \circ (y \circ z) +
  \alpha(x) \circ (z \circ y)$. -/
  prec_prec' : ∀ x y z : A,
    prec (prec x y) (homMap z) = prec (homMap x) (prec y z) + prec (homMap x) (prec z y)

namespace HomZinbielAlgebra

/-- Identity $(x \circ y) \circ \alpha(z) = \alpha(x) \circ (y \circ z) +
\alpha(x) \circ (z \circ y)$. -/
theorem prec_prec (Z : HomZinbielAlgebra R A) (x y z : A) :
    Z.prec (Z.prec x y) (Z.homMap z) =
      Z.prec (Z.homMap x) (Z.prec y z) + Z.prec (Z.homMap x) (Z.prec z y) := Z.prec_prec' x y z

/-- The underlying operations of a `HomZinbielAlgebra` satisfy `IsHomZinbiel`. -/
theorem isHomZinbiel (Z : HomZinbielAlgebra R A) : IsHomZinbiel Z.prec Z.homMap := Z.prec_prec'

/-- Trivial Hom-Zinbiel algebra structure on $A$ with $\circ = 0$ and $\alpha = 0$. -/
def zero : HomZinbielAlgebra R A := ⟨0, 0, fun _ _ _ ↦ (add_zero 0).symm⟩

theorem zero_def :
    (zero : HomZinbielAlgebra R A) = ⟨0, 0, fun _ _ _ ↦ (add_zero 0).symm⟩ := by rfl

/-- Zero instance on `HomZinbielAlgebra R A`. -/
instance instZero : Zero (HomZinbielAlgebra R A) := ⟨zero⟩

/-- Default inhabited instance on `HomZinbielAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (HomZinbielAlgebra R A) := ⟨0⟩

@[simp, grind =] theorem zero_eq_zero : (zero : HomZinbielAlgebra R A) = 0 := by rfl

@[simp, grind =] theorem zero_prec : (0 : HomZinbielAlgebra R A).prec = 0 := by rfl

@[simp, grind =] theorem zero_homMap : (0 : HomZinbielAlgebra R A).homMap = 0 := by rfl

/-- A Hom-Zinbiel algebra $Z$ is multiplicative if $\alpha$ preserves $\circ$. -/
def IsMultiplicative (Z : HomZinbielAlgebra R A) : Prop :=
  ∀ x y : A, Z.homMap (Z.prec x y) = Z.prec (Z.homMap x) (Z.homMap y)

theorem isMultiplicative_def (Z : HomZinbielAlgebra R A) :
    Z.IsMultiplicative =
      ∀ x y : A, Z.homMap (Z.prec x y) = Z.prec (Z.homMap x) (Z.homMap y) := by rfl

theorem isMultiplicative_iff {Z : HomZinbielAlgebra R A} :
    Z.IsMultiplicative ↔ ∀ x y : A, Z.homMap (Z.prec x y) = Z.prec (Z.homMap x) (Z.homMap y) :=
  Iff.rfl

/-- Right-argument exchange identity $(x \circ y) \circ \alpha(z) = (x \circ z) \circ \alpha(y)$. -/
theorem prec_prec_homMap_comm (Z : HomZinbielAlgebra R A) (x y z : A) :
    Z.prec (Z.prec x y) (Z.homMap z) = Z.prec (Z.prec x z) (Z.homMap y) := by
  rw [Z.prec_prec x y z, add_comm, ← Z.prec_prec x z y]

/-- Canonical symmetric Hom-dendriform algebra associated to a Hom-Zinbiel algebra $Z$. -/
def toHomDendriformAlgebra (Z : HomZinbielAlgebra R A) : HomDendriformAlgebra R A where
  prec := Z.prec
  succ := Z.prec.flip
  homMap := Z.homMap
  prec_prec' x y z := by simp only [LinearMap.flip_apply, map_add, Z.prec_prec x y z]
  prec_succ' x y z := by simpa only [LinearMap.flip_apply] using Z.prec_prec_homMap_comm y x z
  succ_succ' x y z := by simp only [LinearMap.flip_apply]; rw [map_add, Z.prec_prec z y x, add_comm]

theorem toHomDendriformAlgebra_prec (Z : HomZinbielAlgebra R A) :
    Z.toHomDendriformAlgebra.prec = Z.prec := by rfl

theorem toHomDendriformAlgebra_succ (Z : HomZinbielAlgebra R A) :
    Z.toHomDendriformAlgebra.succ = Z.prec.flip := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_prec_apply (Z : HomZinbielAlgebra R A) (x y : A) :
    Z.toHomDendriformAlgebra.prec x y = Z.prec x y := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_succ_apply (Z : HomZinbielAlgebra R A) (x y : A) :
    Z.toHomDendriformAlgebra.succ x y = Z.prec y x := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_homMap (Z : HomZinbielAlgebra R A) :
    Z.toHomDendriformAlgebra.homMap = Z.homMap := by rfl

/-- The Hom-dendriform algebra induced by a Hom-Zinbiel algebra is symmetric. -/
theorem isSymmetric_toHomDendriformAlgebra (Z : HomZinbielAlgebra R A) :
    Z.toHomDendriformAlgebra.IsSymmetric := fun _ _ ↦ rfl

/-- Symmetrized product $x *_Z y = x \circ y + y \circ x$ of a Hom-Zinbiel algebra $Z$. -/
def totalMul (Z : HomZinbielAlgebra R A) : A →ₗ[R] A →ₗ[R] A := Z.prec + Z.prec.flip

theorem totalMul_def (Z : HomZinbielAlgebra R A) : Z.totalMul = Z.prec + Z.prec.flip := by rfl

@[simp, grind =] theorem totalMul_apply (Z : HomZinbielAlgebra R A) (x y : A) :
    Z.totalMul x y = Z.prec x y + Z.prec y x := by rfl

/-- Commutativity of the symmetrized product $x *_Z y = x \circ y + y \circ x$. -/
theorem totalMul_comm (Z : HomZinbielAlgebra R A) (x y : A) : Z.totalMul x y = Z.totalMul y x :=
  add_comm (Z.prec x y) (Z.prec y x)

/-- Hom-associativity $(x *_Z y) *_Z \alpha(z) = \alpha(x) *_Z (y *_Z z)$ of `Z.totalMul`. -/
theorem totalMul_homAssoc (Z : HomZinbielAlgebra R A) (x y z : A) :
    Z.totalMul (Z.totalMul x y) (Z.homMap z) = Z.totalMul (Z.homMap x) (Z.totalMul y z) :=
  Z.toHomDendriformAlgebra.totalMul_homAssoc x y z

end HomZinbielAlgebra

namespace HomDendriformAlgebra.IsSymmetric

/-- Extracts the underlying `HomZinbielAlgebra` from a symmetric Hom-dendriform algebra. -/
def toHomZinbielAlgebra {D : HomDendriformAlgebra R A} (hD : D.IsSymmetric) :
    HomZinbielAlgebra R A :=
  ⟨D.prec, D.homMap, fun x y z ↦ by rw [D.prec_prec x y z, ← hD z y, map_add]⟩

@[simp, grind =] theorem toHomZinbielAlgebra_prec {D : HomDendriformAlgebra R A}
    (hD : D.IsSymmetric) : hD.toHomZinbielAlgebra.prec = D.prec := by rfl

@[simp, grind =] theorem toHomZinbielAlgebra_homMap {D : HomDendriformAlgebra R A}
    (hD : D.IsSymmetric) : hD.toHomZinbielAlgebra.homMap = D.homMap := by rfl

@[simp, grind =] theorem toHomDendriformAlgebra_toHomZinbielAlgebra {D : HomDendriformAlgebra R A}
    (hD : D.IsSymmetric) : hD.toHomZinbielAlgebra.toHomDendriformAlgebra = D :=
  HomDendriformAlgebra.ext (by rfl) (LinearMap.ext₂ fun x y ↦ hD y x) (by rfl)

end HomDendriformAlgebra.IsSymmetric

namespace HomZinbielAlgebra

/-- Passing from a Hom-Zinbiel algebra to a symmetric Hom-dendriform algebra and back is the
identity. -/
@[simp, grind =] theorem toHomZinbielAlgebra_toHomDendriformAlgebra (Z : HomZinbielAlgebra R A) :
    Z.isSymmetric_toHomDendriformAlgebra.toHomZinbielAlgebra = Z :=
  HomZinbielAlgebra.ext (by rfl) (by rfl)

/-- Canonical bijection between Hom-Zinbiel and symmetric Hom-dendriform algebras on $A$. -/
def equivSymmetricHomDendriform :
    HomZinbielAlgebra R A ≃ { D : HomDendriformAlgebra R A // D.IsSymmetric } where
  toFun Z := ⟨Z.toHomDendriformAlgebra, Z.isSymmetric_toHomDendriformAlgebra⟩
  invFun D := D.property.toHomZinbielAlgebra
  left_inv Z := Z.toHomZinbielAlgebra_toHomDendriformAlgebra
  right_inv D := Subtype.ext D.property.toHomDendriformAlgebra_toHomZinbielAlgebra

theorem equivSymmetricHomDendriform_def :
    (equivSymmetricHomDendriform :
      HomZinbielAlgebra R A ≃ { D : HomDendriformAlgebra R A // D.IsSymmetric }) =
      ⟨fun Z ↦ ⟨Z.toHomDendriformAlgebra, Z.isSymmetric_toHomDendriformAlgebra⟩,
        fun D ↦ D.property.toHomZinbielAlgebra,
        fun Z ↦ Z.toHomZinbielAlgebra_toHomDendriformAlgebra,
        fun D ↦ Subtype.ext D.property.toHomDendriformAlgebra_toHomZinbielAlgebra⟩ := by rfl

@[simp, grind =] theorem equivSymmetricHomDendriform_apply (Z : HomZinbielAlgebra R A) :
    equivSymmetricHomDendriform Z =
      ⟨Z.toHomDendriformAlgebra, Z.isSymmetric_toHomDendriformAlgebra⟩ := by rfl

@[simp, grind =] theorem equivSymmetricHomDendriform_symm_apply
    (D : { D : HomDendriformAlgebra R A // D.IsSymmetric }) :
    equivSymmetricHomDendriform.symm D = D.property.toHomZinbielAlgebra := by rfl

end HomZinbielAlgebra

end Dialgebra

namespace ZinbielAlgebra

open Dialgebra

/-- Untwisted embedding of a Zinbiel algebra with $\alpha = \mathrm{id}_A$. -/
def toHomZinbielAlgebra (Z : ZinbielAlgebra R A) : HomZinbielAlgebra R A :=
  ⟨Z.prec, LinearMap.id, fun x y z ↦ by simp only [LinearMap.id_apply]; rw [Z.prec_prec, map_add]⟩

theorem toHomZinbielAlgebra_prec (Z : ZinbielAlgebra R A) :
    Z.toHomZinbielAlgebra.prec = Z.prec := by rfl

@[simp, grind =] theorem toHomZinbielAlgebra_prec_apply (Z : ZinbielAlgebra R A) (x y : A) :
    Z.toHomZinbielAlgebra.prec x y = Z.prec x y := by rfl

@[simp, grind =] theorem toHomZinbielAlgebra_homMap (Z : ZinbielAlgebra R A) :
    Z.toHomZinbielAlgebra.homMap = LinearMap.id := by rfl

/-- Donald Yau's twist of a Zinbiel algebra $Z$ along a Zinbiel endomorphism $\alpha$. -/
def yauTwist (Z : ZinbielAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsZinbielHom Z.prec Z.prec α) : HomZinbielAlgebra R A where
  prec := Z.prec.compr₂ α
  homMap := α
  prec_prec' x y z := by
    have hp := isZinbielHom_iff.mp hα; simp only [LinearMap.compr₂_apply]
    rw [← hp (Z.prec x y) z, ← hp x (Z.prec y z), ← hp x (Z.prec z y), Z.prec_prec,
      map_add, map_add, map_add]

theorem yauTwist_prec (Z : ZinbielAlgebra R A) (α : A →ₗ[R] A) (hα : IsZinbielHom Z.prec Z.prec α) :
    (Z.yauTwist α hα).prec = Z.prec.compr₂ α := by rfl

@[simp, grind =] theorem yauTwist_prec_apply (Z : ZinbielAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsZinbielHom Z.prec Z.prec α) (x y : A) :
    (Z.yauTwist α hα).prec x y = α (Z.prec x y) := by rfl

@[simp, grind =] theorem yauTwist_homMap (Z : ZinbielAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsZinbielHom Z.prec Z.prec α) : (Z.yauTwist α hα).homMap = α := by rfl

/-- Yau's twist of a Zinbiel algebra by a Zinbiel endomorphism is multiplicative. -/
theorem isMultiplicative_yauTwist (Z : ZinbielAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsZinbielHom Z.prec Z.prec α) : (Z.yauTwist α hα).IsMultiplicative :=
  fun x y ↦ congrArg α (isZinbielHom_iff.mp hα x y)

end ZinbielAlgebra

end HomZinbiel

/-! ### 3. Left and right dipterous and Hom-dipterous algebras -/

section Dipterous

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

namespace Dialgebra

/-- Two $R$-bilinear operations `mul` ($*$) and `succ` ($\succ$) on $A$ form a left dipterous pair
if $(x * y) \succ z = x \succ (y \succ z)$ and $(x * y) * z = x * (y * z)$. -/
def IsLeftDipterous (mul succ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, succ (mul x y) z = succ x (succ y z)) ∧
    ∀ x y z : A, mul (mul x y) z = mul x (mul y z)

theorem isLeftDipterous_def (mul succ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftDipterous mul succ =
      ((∀ x y z : A, succ (mul x y) z = succ x (succ y z)) ∧
        ∀ x y z : A, mul (mul x y) z = mul x (mul y z)) := by rfl

lemma isLeftDipterous_iff {mul succ : A →ₗ[R] A →ₗ[R] A} :
    IsLeftDipterous mul succ ↔
      (∀ x y z : A, succ (mul x y) z = succ x (succ y z)) ∧
        ∀ x y z : A, mul (mul x y) z = mul x (mul y z) := Iff.rfl

variable (R A) in
/-- A left dipterous algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure LeftDipterousAlgebra where
  /-- The associative operation $* : A \to_R A \to_R A$. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The right dipterous operation $\succ : A \to_R A \to_R A$. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- Left dipterous identity $(x * y) \succ z = x \succ (y \succ z)$. -/
  succ_mul' : ∀ x y z : A, succ (mul x y) z = succ x (succ y z)
  /-- Associativity $(x * y) * z = x * (y * z)$ of `mul`. -/
  mul_assoc' : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)

namespace LeftDipterousAlgebra

/-- Identity $(x * y) \succ z = x \succ (y \succ z)$. -/
theorem succ_mul (D : LeftDipterousAlgebra R A) (x y z : A) :
    D.succ (D.mul x y) z = D.succ x (D.succ y z) := D.succ_mul' x y z

/-- Associativity $(x * y) * z = x * (y * z)$ of `D.mul`. -/
protected theorem mul_assoc (D : LeftDipterousAlgebra R A) (x y z : A) :
    D.mul (D.mul x y) z = D.mul x (D.mul y z) := D.mul_assoc' x y z

/-- The underlying operations of a `LeftDipterousAlgebra` satisfy `IsLeftDipterous`. -/
theorem isLeftDipterous (D : LeftDipterousAlgebra R A) : IsLeftDipterous D.mul D.succ :=
  ⟨D.succ_mul', D.mul_assoc'⟩

/-- Zero instance on `LeftDipterousAlgebra R A`. -/
instance instZero : Zero (LeftDipterousAlgebra R A) := ⟨⟨0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Default inhabited instance on `LeftDipterousAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (LeftDipterousAlgebra R A) := ⟨0⟩

end LeftDipterousAlgebra

section LeftDipterousHom
variable {B : Type*} [AddCommMonoid B] [Module R B]

/-- Predicate asserting that $f : A \to_R B$ is a homomorphism of left dipterous algebras. -/
def IsLeftDipterousHom (D₁ : LeftDipterousAlgebra R A) (D₂ : LeftDipterousAlgebra R B)
    (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y)) ∧
    ∀ x y : A, f (D₁.succ x y) = D₂.succ (f x) (f y)

theorem isLeftDipterousHom_def (D₁ : LeftDipterousAlgebra R A) (D₂ : LeftDipterousAlgebra R B)
    (f : A →ₗ[R] B) :
    IsLeftDipterousHom D₁ D₂ f =
      ((∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y)) ∧
        ∀ x y : A, f (D₁.succ x y) = D₂.succ (f x) (f y)) := by rfl

lemma isLeftDipterousHom_iff {D₁ : LeftDipterousAlgebra R A}
    {D₂ : LeftDipterousAlgebra R B} {f : A →ₗ[R] B} :
    IsLeftDipterousHom D₁ D₂ f ↔
      (∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y)) ∧
        ∀ x y : A, f (D₁.succ x y) = D₂.succ (f x) (f y) := Iff.rfl

end LeftDipterousHom

/-- Two $R$-bilinear operations `prec` ($\prec$) and `mul` ($*$) on $A$ form a right dipterous pair
if $(x \prec y) \prec z = x \prec (y * z)$ and $(x * y) * z = x * (y * z)$. -/
def IsRightDipterous (prec mul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, prec (prec x y) z = prec x (mul y z)) ∧
    ∀ x y z : A, mul (mul x y) z = mul x (mul y z)

theorem isRightDipterous_def (prec mul : A →ₗ[R] A →ₗ[R] A) :
    IsRightDipterous prec mul =
      ((∀ x y z : A, prec (prec x y) z = prec x (mul y z)) ∧
        ∀ x y z : A, mul (mul x y) z = mul x (mul y z)) := by rfl

lemma isRightDipterous_iff {prec mul : A →ₗ[R] A →ₗ[R] A} :
    IsRightDipterous prec mul ↔
      (∀ x y z : A, prec (prec x y) z = prec x (mul y z)) ∧
        ∀ x y z : A, mul (mul x y) z = mul x (mul y z) := Iff.rfl

variable (R A) in
/-- A right dipterous algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure RightDipterousAlgebra where
  /-- The left dipterous operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The associative operation $* : A \to_R A \to_R A$. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Right dipterous identity $(x \prec y) \prec z = x \prec (y * z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (mul y z)
  /-- Associativity $(x * y) * z = x * (y * z)$ of `mul`. -/
  mul_assoc' : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)

namespace RightDipterousAlgebra

/-- Identity $(x \prec y) \prec z = x \prec (y * z)$. -/
theorem prec_prec (D : RightDipterousAlgebra R A) (x y z : A) :
    D.prec (D.prec x y) z = D.prec x (D.mul y z) := D.prec_prec' x y z

/-- Associativity $(x * y) * z = x * (y * z)$ of `D.mul`. -/
protected theorem mul_assoc (D : RightDipterousAlgebra R A) (x y z : A) :
    D.mul (D.mul x y) z = D.mul x (D.mul y z) := D.mul_assoc' x y z

/-- The underlying operations of a `RightDipterousAlgebra` satisfy `IsRightDipterous`. -/
theorem isRightDipterous (D : RightDipterousAlgebra R A) : IsRightDipterous D.prec D.mul :=
  ⟨D.prec_prec', D.mul_assoc'⟩

/-- Zero instance on `RightDipterousAlgebra R A`. -/
instance instZero : Zero (RightDipterousAlgebra R A) := ⟨⟨0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Default inhabited instance on `RightDipterousAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (RightDipterousAlgebra R A) := ⟨0⟩

end RightDipterousAlgebra

section RightDipterousHom
variable {B : Type*} [AddCommMonoid B] [Module R B]

/-- Predicate asserting that $f : A \to_R B$ is a homomorphism of right dipterous algebras. -/
def IsRightDipterousHom (D₁ : RightDipterousAlgebra R A) (D₂ : RightDipterousAlgebra R B)
    (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (D₁.prec x y) = D₂.prec (f x) (f y)) ∧
    ∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y)

theorem isRightDipterousHom_def (D₁ : RightDipterousAlgebra R A) (D₂ : RightDipterousAlgebra R B)
    (f : A →ₗ[R] B) :
    IsRightDipterousHom D₁ D₂ f =
      ((∀ x y : A, f (D₁.prec x y) = D₂.prec (f x) (f y)) ∧
        ∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y)) := by rfl

lemma isRightDipterousHom_iff {D₁ : RightDipterousAlgebra R A}
    {D₂ : RightDipterousAlgebra R B} {f : A →ₗ[R] B} :
    IsRightDipterousHom D₁ D₂ f ↔
      (∀ x y : A, f (D₁.prec x y) = D₂.prec (f x) (f y)) ∧
        ∀ x y : A, f (D₁.mul x y) = D₂.mul (f x) (f y) := Iff.rfl

end RightDipterousHom

/-- Operations `mul` ($*$), `succ` ($\succ$), and `homMap` ($\alpha$) on $A$ satisfy the left
Hom-dipterous identities if $(x * y) \succ \alpha(z) = \alpha(x) \succ (y \succ z)$ and
$(x * y) * \alpha(z) = \alpha(x) * (y * z)$. -/
def IsLeftHomDipterous (mul succ : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) : Prop :=
  (∀ x y z : A, succ (mul x y) (homMap z) = succ (homMap x) (succ y z)) ∧
    ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)

theorem isLeftHomDipterous_def (mul succ : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) :
    IsLeftHomDipterous mul succ homMap =
      ((∀ x y z : A, succ (mul x y) (homMap z) = succ (homMap x) (succ y z)) ∧
        ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)) := by rfl

lemma isLeftHomDipterous_iff {mul succ : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A} :
    IsLeftHomDipterous mul succ homMap ↔
      (∀ x y z : A, succ (mul x y) (homMap z) = succ (homMap x) (succ y z)) ∧
        ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z) := Iff.rfl

variable (R A) in
/-- A left Hom-dipterous algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure LeftHomDipterousAlgebra where
  /-- The Hom-associative operation $* : A \to_R A \to_R A$. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The right Hom-dipterous operation $\succ : A \to_R A \to_R A$. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- The $R$-linear twisting map $\alpha : A \to_R A$. -/
  homMap : A →ₗ[R] A
  /-- Identity $(x * y) \succ \alpha(z) = \alpha(x) \succ (y \succ z)$. -/
  succ_mul_homAssoc' : ∀ x y z : A, succ (mul x y) (homMap z) = succ (homMap x) (succ y z)
  /-- Hom-associativity $(x * y) * \alpha(z) = \alpha(x) * (y * z)$ of `mul`. -/
  mul_homAssoc' : ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)

namespace LeftHomDipterousAlgebra

/-- Identity $(x * y) \succ \alpha(z) = \alpha(x) \succ (y \succ z)$. -/
theorem succ_mul_homAssoc (D : LeftHomDipterousAlgebra R A) (x y z : A) :
    D.succ (D.mul x y) (D.homMap z) = D.succ (D.homMap x) (D.succ y z) := D.succ_mul_homAssoc' x y z

/-- Hom-associativity $(x * y) * \alpha(z) = \alpha(x) * (y * z)$ of `D.mul`. -/
theorem mul_homAssoc (D : LeftHomDipterousAlgebra R A) (x y z : A) :
    D.mul (D.mul x y) (D.homMap z) = D.mul (D.homMap x) (D.mul y z) := D.mul_homAssoc' x y z

/-- The underlying operations of a `LeftHomDipterousAlgebra` satisfy `IsLeftHomDipterous`. -/
theorem isLeftHomDipterous (D : LeftHomDipterousAlgebra R A) :
    IsLeftHomDipterous D.mul D.succ D.homMap := ⟨D.succ_mul_homAssoc', D.mul_homAssoc'⟩

/-- Zero instance on `LeftHomDipterousAlgebra R A`. -/
instance instZero : Zero (LeftHomDipterousAlgebra R A) :=
  ⟨⟨0, 0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Default inhabited instance on `LeftHomDipterousAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (LeftHomDipterousAlgebra R A) := ⟨0⟩

/-- A left Hom-dipterous algebra $D$ is multiplicative if $\alpha$ preserves $*$ and $\succ$. -/
def IsMultiplicative (D : LeftHomDipterousAlgebra R A) : Prop :=
  (∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y)) ∧
    ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y)

theorem isMultiplicative_def (D : LeftHomDipterousAlgebra R A) :
    D.IsMultiplicative =
      ((∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y)) := by rfl

theorem isMultiplicative_iff {D : LeftHomDipterousAlgebra R A} :
    D.IsMultiplicative ↔
      (∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.succ x y) = D.succ (D.homMap x) (D.homMap y) := Iff.rfl

end LeftHomDipterousAlgebra

/-- Operations `prec` ($\prec$), `mul` ($*$), and `homMap` ($\alpha$) on $A$ satisfy the right
Hom-dipterous identities if $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y * z)$ and
$(x * y) * \alpha(z) = \alpha(x) * (y * z)$. -/
def IsRightHomDipterous (prec mul : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) : Prop :=
  (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (mul y z)) ∧
    ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)

theorem isRightHomDipterous_def (prec mul : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) :
    IsRightHomDipterous prec mul homMap =
      ((∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (mul y z)) ∧
        ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)) := by rfl

lemma isRightHomDipterous_iff {prec mul : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A} :
    IsRightHomDipterous prec mul homMap ↔
      (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (mul y z)) ∧
        ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z) := Iff.rfl

variable (R A) in
/-- A right Hom-dipterous algebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure RightHomDipterousAlgebra where
  /-- The left Hom-dipterous operation $\prec : A \to_R A \to_R A$. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- The Hom-associative operation $* : A \to_R A \to_R A$. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The $R$-linear twisting map $\alpha : A \to_R A$. -/
  homMap : A →ₗ[R] A
  /-- Identity $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y * z)$. -/
  prec_prec_homAssoc' : ∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (mul y z)
  /-- Hom-associativity $(x * y) * \alpha(z) = \alpha(x) * (y * z)$ of `mul`. -/
  mul_homAssoc' : ∀ x y z : A, mul (mul x y) (homMap z) = mul (homMap x) (mul y z)

namespace RightHomDipterousAlgebra

/-- Identity $(x \prec y) \prec \alpha(z) = \alpha(x) \prec (y * z)$. -/
theorem prec_prec_homAssoc (D : RightHomDipterousAlgebra R A) (x y z : A) :
    D.prec (D.prec x y) (D.homMap z) = D.prec (D.homMap x) (D.mul y z) :=
  D.prec_prec_homAssoc' x y z

/-- Hom-associativity $(x * y) * \alpha(z) = \alpha(x) * (y * z)$ of `D.mul`. -/
theorem mul_homAssoc (D : RightHomDipterousAlgebra R A) (x y z : A) :
    D.mul (D.mul x y) (D.homMap z) = D.mul (D.homMap x) (D.mul y z) := D.mul_homAssoc' x y z

/-- The underlying operations of a `RightHomDipterousAlgebra` satisfy `IsRightHomDipterous`. -/
theorem isRightHomDipterous (D : RightHomDipterousAlgebra R A) :
    IsRightHomDipterous D.prec D.mul D.homMap := ⟨D.prec_prec_homAssoc', D.mul_homAssoc'⟩

/-- Zero instance on `RightHomDipterousAlgebra R A`. -/
instance instZero : Zero (RightHomDipterousAlgebra R A) :=
  ⟨⟨0, 0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Default inhabited instance on `RightHomDipterousAlgebra R A` given by the zero structure. -/
instance instInhabited : Inhabited (RightHomDipterousAlgebra R A) := ⟨0⟩

/-- A right Hom-dipterous algebra $D$ is multiplicative if $\alpha$ preserves $\prec$ and $*$. -/
def IsMultiplicative (D : RightHomDipterousAlgebra R A) : Prop :=
  (∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
    ∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y)

theorem isMultiplicative_def (D : RightHomDipterousAlgebra R A) :
    D.IsMultiplicative =
      ((∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y)) := by rfl

theorem isMultiplicative_iff {D : RightHomDipterousAlgebra R A} :
    D.IsMultiplicative ↔
      (∀ x y : A, D.homMap (D.prec x y) = D.prec (D.homMap x) (D.homMap y)) ∧
        ∀ x y : A, D.homMap (D.mul x y) = D.mul (D.homMap x) (D.homMap y) := Iff.rfl

end RightHomDipterousAlgebra

namespace LeftDipterousAlgebra

/-- Yau's twist of a left dipterous algebra $D$ along a left dipterous endomorphism $\alpha$. -/
def yauTwist (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) : LeftHomDipterousAlgebra R A where
  mul := D.mul.compr₂ α
  succ := D.succ.compr₂ α
  homMap := α
  succ_mul_homAssoc' x y z := by
    rcases hα with ⟨_, hs⟩
    simp only [LinearMap.compr₂_apply]; rw [← hs (D.mul x y) z, ← hs x (D.succ y z), D.succ_mul]
  mul_homAssoc' x y z := by
    rcases hα with ⟨hm, _⟩
    simp only [LinearMap.compr₂_apply]; rw [← hm (D.mul x y) z, ← hm x (D.mul y z), D.mul_assoc]

theorem yauTwist_mul (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) : (D.yauTwist α hα).mul = D.mul.compr₂ α := by rfl

theorem yauTwist_succ (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) : (D.yauTwist α hα).succ = D.succ.compr₂ α := by rfl

@[simp, grind =] theorem yauTwist_mul_apply (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) (x y : A) :
    (D.yauTwist α hα).mul x y = α (D.mul x y) := by rfl

@[simp, grind =] theorem yauTwist_succ_apply (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) (x y : A) :
    (D.yauTwist α hα).succ x y = α (D.succ x y) := by rfl

@[simp, grind =] theorem yauTwist_homMap (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) : (D.yauTwist α hα).homMap = α := by rfl

/-- Yau's twist of a left dipterous algebra by a left dipterous endomorphism is multiplicative. -/
theorem isMultiplicative_yauTwist (D : LeftDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsLeftDipterousHom D D α) : (D.yauTwist α hα).IsMultiplicative :=
  ⟨fun x y ↦ congrArg α (hα.1 x y), fun x y ↦ congrArg α (hα.2 x y)⟩

end LeftDipterousAlgebra

namespace RightDipterousAlgebra

/-- Yau's twist of a right dipterous algebra $D$ along a right dipterous endomorphism $\alpha$. -/
def yauTwist (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) : RightHomDipterousAlgebra R A where
  prec := D.prec.compr₂ α
  mul := D.mul.compr₂ α
  homMap := α
  prec_prec_homAssoc' x y z := by
    rcases hα with ⟨hp, _⟩
    simp only [LinearMap.compr₂_apply]; rw [← hp (D.prec x y) z, ← hp x (D.mul y z), D.prec_prec]
  mul_homAssoc' x y z := by
    rcases hα with ⟨_, hm⟩
    simp only [LinearMap.compr₂_apply]; rw [← hm (D.mul x y) z, ← hm x (D.mul y z), D.mul_assoc]

theorem yauTwist_prec (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) : (D.yauTwist α hα).prec = D.prec.compr₂ α := by rfl

theorem yauTwist_mul (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) : (D.yauTwist α hα).mul = D.mul.compr₂ α := by rfl

@[simp, grind =] theorem yauTwist_prec_apply (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) (x y : A) :
    (D.yauTwist α hα).prec x y = α (D.prec x y) := by rfl

@[simp, grind =] theorem yauTwist_mul_apply (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) (x y : A) :
    (D.yauTwist α hα).mul x y = α (D.mul x y) := by rfl

@[simp, grind =] theorem yauTwist_homMap (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) : (D.yauTwist α hα).homMap = α := by rfl

/-- Yau's twist of a right dipterous algebra by a right dipterous endomorphism is multiplicative. -/
theorem isMultiplicative_yauTwist (D : RightDipterousAlgebra R A) (α : A →ₗ[R] A)
    (hα : IsRightDipterousHom D D α) : (D.yauTwist α hα).IsMultiplicative :=
  ⟨fun x y ↦ congrArg α (hα.1 x y), fun x y ↦ congrArg α (hα.2 x y)⟩

end RightDipterousAlgebra

end Dialgebra

end Dipterous

/-! ### 4. `[Nontrivial]` positive and negative witnesses -/

namespace Dialgebra

section Witnesses

variable (R : Type*) [CommSemiring R]

/-- $R$-bilinear operation $(x_1, x_2) \circ (y_1, y_2) = (x_2 y_2, 0)$ on $R \times R$. -/
def sndMulPrec : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.2 * y.2, (0 : R)))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul]) (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add]) (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem sndMulPrec_def :
    sndMulPrec R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.2 * y.2, (0 : R)))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul]) (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) := by
  rfl

@[simp, grind =] theorem sndMulPrec_apply (x y : R × R) :
    sndMulPrec R x y = (x.2 * y.2, 0) := by rfl

/-- Unipotent shear $R$-linear map $\alpha(x_1, x_2) = (x_1 + x_2, x_2)$ on $R \times R$. -/
def shearHomMap : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.fst R R R + LinearMap.snd R R R).prod (LinearMap.snd R R R)

theorem shearHomMap_def :
    shearHomMap R =
      (LinearMap.fst R R R + LinearMap.snd R R R).prod (LinearMap.snd R R R) := by rfl

@[simp, grind =] theorem shearHomMap_apply (x : R × R) :
    shearHomMap R x = (x.1 + x.2, x.2) := by rfl

/-- `(Dialgebra.sndMulPrec R, Dialgebra.shearHomMap R)` satisfies the Hom-Zinbiel identity. -/
theorem isHomZinbiel_sndMulPrec_shearHomMap : IsHomZinbiel (sndMulPrec R) (shearHomMap R) := by
  intro x y z; ext <;> simp

/-- Nontrivial multiplicative Hom-Zinbiel algebra on $R \times R$ with
$(x_1, x_2) \circ (y_1, y_2) = (x_2 y_2, 0)$ and $\alpha(x_1, x_2) = (x_1 + x_2, x_2)$. -/
def shearHomZinbielAlgebra : HomZinbielAlgebra R (R × R) :=
  ⟨sndMulPrec R, shearHomMap R, isHomZinbiel_iff.mp (isHomZinbiel_sndMulPrec_shearHomMap R)⟩

theorem shearHomZinbielAlgebra_def :
    shearHomZinbielAlgebra R =
      ⟨sndMulPrec R, shearHomMap R,
        isHomZinbiel_iff.mp (isHomZinbiel_sndMulPrec_shearHomMap R)⟩ := by rfl

theorem shearHomZinbielAlgebra_prec :
    (shearHomZinbielAlgebra R).prec = sndMulPrec R := by rfl

theorem shearHomZinbielAlgebra_homMap :
    (shearHomZinbielAlgebra R).homMap = shearHomMap R := by rfl

@[simp, grind =] theorem shearHomZinbielAlgebra_prec_apply (x y : R × R) :
    (shearHomZinbielAlgebra R).prec x y = (x.2 * y.2, 0) := by rfl

@[simp, grind =] theorem shearHomZinbielAlgebra_homMap_apply (x : R × R) :
    (shearHomZinbielAlgebra R).homMap x = (x.1 + x.2, x.2) := by rfl

/-- `Dialgebra.shearHomZinbielAlgebra R` is multiplicative. -/
theorem isMultiplicative_shearHomZinbielAlgebra : (shearHomZinbielAlgebra R).IsMultiplicative := by
  intro x y; ext <;> simp

/-- Over a nontrivial commutative semiring $R$, `Dialgebra.sndMulPrec R` is nonzero. -/
theorem sndMulPrec_ne_zero [Nontrivial R] : sndMulPrec R ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (0, 1) (0, 1)).1) h
  simp only [sndMulPrec_apply, mul_one, LinearMap.zero_apply, Prod.fst_zero] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative semiring $R$, `Dialgebra.shearHomMap R` is not the identity
map. -/
theorem shearHomMap_ne_id [Nontrivial R] :
    shearHomMap R ≠ (LinearMap.id : (R × R) →ₗ[R] (R × R)) := fun h ↦ by
  have h1 := congrArg (fun f : (R × R) →ₗ[R] (R × R) ↦ (f (0, 1)).1) h
  simp only [shearHomMap_apply, zero_add, LinearMap.id_apply] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative semiring $R$, $R \times R$ carries a nonzero multiplicative
Hom-Zinbiel algebra structure whose twisting map is not the identity. -/
theorem exists_nontrivial_homZinbielAlgebra [Nontrivial R] :
    ∃ Z : HomZinbielAlgebra R (R × R),
      Z.prec ≠ 0 ∧ Z.IsMultiplicative ∧ Z.homMap ≠ LinearMap.id :=
  ⟨shearHomZinbielAlgebra R, sndMulPrec_ne_zero R, isMultiplicative_shearHomZinbielAlgebra R,
    shearHomMap_ne_id R⟩

/-- Over a nontrivial commutative semiring $R$, $R \times R$ carries a nonzero symmetric
multiplicative Hom-dendriform algebra structure whose twisting map is not the identity. -/
theorem exists_nontrivial_homDendriformAlgebra [Nontrivial R] :
    ∃ D : HomDendriformAlgebra R (R × R),
      D.prec ≠ 0 ∧ D.IsSymmetric ∧ D.IsMultiplicative ∧ D.homMap ≠ LinearMap.id :=
  ⟨(shearHomZinbielAlgebra R).toHomDendriformAlgebra, sndMulPrec_ne_zero R,
    (shearHomZinbielAlgebra R).isSymmetric_toHomDendriformAlgebra,
    ⟨isMultiplicative_shearHomZinbielAlgebra R,
      fun x y ↦ isMultiplicative_shearHomZinbielAlgebra R y x⟩, shearHomMap_ne_id R⟩

end Witnesses

section IntCounterexamples

/-- Standard integer multiplication `LinearMap.mul ℤ ℤ` with identity twisting map does not satisfy
`IsHomZinbiel` ($1 \neq 2$ at $(1, 1, 1)$). -/
theorem not_isHomZinbiel_int_mul : ¬ IsHomZinbiel (LinearMap.mul ℤ ℤ) LinearMap.id := fun h ↦ by
  have h1 := h 1 1 1; simp only [LinearMap.mul_apply', LinearMap.id_apply] at h1; omega

/-- The pair `(LinearMap.mul ℤ ℤ, LinearMap.mul ℤ ℤ)` with identity twisting map does not satisfy
`IsHomDendriform` ($1 \neq 2$ at $(1, 1, 1)$). -/
theorem not_isHomDendriform_int_mul :
    ¬ IsHomDendriform (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) LinearMap.id := fun h ↦ by
  have h1 := h.1 1 1 1; simp only [LinearMap.mul_apply', LinearMap.id_apply] at h1; omega

end IntCounterexamples

end Dialgebra
