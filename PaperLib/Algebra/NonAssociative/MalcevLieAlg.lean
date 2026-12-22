module

public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.Algebra.NonAssoc.Malcev.Sagle
public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Multiplication Lie Algebras and Abelian Ideal Chains of Malcev Algebras

This module develops the structural machinery for finite-dimensional Malcev algebras over fields
of characteristic zero needed for the Kaygorodov–Popov invertible Leibniz-derivation theorem:

1. **Ideals, subalgebras, quotients, and base change**: `MalcevIdeal`, `SubMalcev`, `MalcevQuot`,
   and `MalcevBaseChange` (equipping `S ⊗[K] MalcevBracketRing M` with a `MalcevAlgebra S`
   structure via linearization of the Malcev identity in characteristic zero).
2. **Multiplication Lie algebra $\mathcal{L}(M) = L(M) + D(M, M)$**: left multiplication
   operators `mulL K M x`, Sagle inner derivations `innerD K M a b`, the multiplication Lie
   algebra `mulLieAlg K M`, and its decomposition `mulLieAlg K M ≤ L(M) + D(M, M)`.
3. **Abelian ideal theorem and ideal-chain solvability**: every nonzero nilpotent ideal $I$ of a
   Malcev algebra $M$ contains a nonzero abelian ideal of $M$, hence admits a finite chain of
   ideals of $M$ with abelian quotients; any chain of ideals with abelian quotients yields
   solvability of the associated Lie ideal `idealMulLieIdeal I ≤ mulLieAlg K M`.

## Main declarations

* `PaperLib.MalcevAlgebra.MalcevIdeal`
* `PaperLib.MalcevAlgebra.SubMalcev`
* `PaperLib.MalcevAlgebra.MalcevQuot`
* `PaperLib.MalcevAlgebra.MalcevBaseChange`
* `PaperLib.MalcevAlgebra.mulL`
* `PaperLib.MalcevAlgebra.innerD`
* `PaperLib.MalcevAlgebra.IsDer`
* `PaperLib.MalcevAlgebra.mulLieAlg`
* `PaperLib.MalcevAlgebra.exists_nonzero_abelian_ideal_of_nilpotent_ideal`
* `PaperLib.MalcevAlgebra.HasAbelianIdealChain`
* `PaperLib.MalcevAlgebra.hasAbelianIdealChain_of_nilpotent_ideal`
* `PaperLib.MalcevAlgebra.isSolvable_mulLieAlg_of_chain`

## References

* A. A. Sagle, *Malcev algebras*, Trans. Amer. Math. Soc. 101 (1961), 426–458.
* E. N. Kuz'min, *Mal'tsev algebras and their representations*, Algebra and Logic 7 (1968),
  233–244.
* I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras by
  invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.MalcevAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Ideals, subalgebras, quotients, and base change of Malcev algebras -/

section IdealSubQuot

/-- A two-sided ideal of a Malcev `K`-algebra `M`. -/
structure MalcevIdeal (K M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M] where
  /-- Underlying `K`-submodule of the ideal. -/
  toSubmodule : Submodule K M
  /-- Closure under left multiplication by arbitrary elements of `M`. -/
  lie_mem : ∀ m : M, ∀ x ∈ toSubmodule, ⁅m, x⁆ ∈ toSubmodule

/-- A Malcev subalgebra of `M`. -/
structure SubMalcev (K M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M] where
  /-- Underlying `K`-submodule of the subalgebra. -/
  toSubmodule : Submodule K M
  /-- Closure under the Malcev bracket. -/
  lie_mem : ∀ x ∈ toSubmodule, ∀ y ∈ toSubmodule, ⁅x, y⁆ ∈ toSubmodule

/-- Bilinear bracket map `M →ₗ[K] M →ₗ[K] M`. -/
def bracketBilin (K M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M] :
    M →ₗ[K] M →ₗ[K] M where
  toFun x :=
    { toFun := fun y ↦ ⁅x, y⁆
      map_add' := fun y z ↦ MalcevRing.lie_add x y z
      map_smul' := fun r y ↦ MalcevAlgebra.lie_smul r x y }
  map_add' x y := by ext z; exact MalcevRing.add_lie x y z
  map_smul' r x := by ext z; exact MalcevAlgebra.smul_lie r x z

variable {K : Type*} {M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]

/-- Right-closure of a `MalcevIdeal` under the Malcev bracket. -/
theorem MalcevIdeal.lie_mem_right (I : MalcevIdeal K M) {x : M}
    (hx : x ∈ I.toSubmodule) (m : M) : ⁅x, m⁆ ∈ I.toSubmodule := by
  rw [MalcevRing.lie_skew x m]
  exact I.toSubmodule.neg_mem (I.lie_mem m x hx)

/-- Every `MalcevIdeal` is invariant under Sagle's inner endomorphism `sagleInnerEnd a b`. -/
theorem MalcevIdeal.sagleInnerEnd_mem (I : MalcevIdeal K M) (a b : M) {x : M}
    (hx : x ∈ I.toSubmodule) : MalcevRing.sagleInnerEnd a b x ∈ I.toSubmodule := by
  rw [MalcevRing.sagleInnerEnd_apply]
  exact I.toSubmodule.add_mem
    (I.toSubmodule.sub_mem (I.lie_mem a _ (I.lie_mem b x hx)) (I.lie_mem b _ (I.lie_mem a x hx)))
    (I.lie_mem ⁅a, b⁆ x hx)

/-- If `a ∈ I`, then `sagleInnerEnd a b z ∈ I` for all `b, z : M`. -/
theorem MalcevIdeal.sagleInnerEnd_mem_of_left (I : MalcevIdeal K M) {a : M}
    (ha : a ∈ I.toSubmodule) (b z : M) : MalcevRing.sagleInnerEnd a b z ∈ I.toSubmodule := by
  rw [MalcevRing.sagleInnerEnd_apply]
  exact I.toSubmodule.add_mem
    (I.toSubmodule.sub_mem (I.lie_mem_right ha ⁅b, z⁆) (I.lie_mem b _ (I.lie_mem_right ha z)))
    (I.lie_mem_right (I.lie_mem_right ha b) z)

/-- View a `MalcevIdeal` as a `SubMalcev`. -/
@[expose] def MalcevIdeal.toSubMalcev (I : MalcevIdeal K M) : SubMalcev K M where
  toSubmodule := I.toSubmodule
  lie_mem x _ y hy := I.lie_mem x y hy

/-- Bracket on a `SubMalcev` inherited from `M`. -/
instance instBracketSubMalcev {B : SubMalcev K M} :
    Bracket B.toSubmodule B.toSubmodule where
  bracket x y := ⟨⁅x.val, y.val⁆, B.lie_mem x.val x.property y.val y.property⟩

/-- `MalcevRing` structure on a `SubMalcev`. -/
instance instMalcevRingSubMalcev {B : SubMalcev K M} : MalcevRing B.toSubmodule where
  add_lie x y z := Subtype.ext (MalcevRing.add_lie x.val y.val z.val)
  lie_add x y z := Subtype.ext (MalcevRing.lie_add x.val y.val z.val)
  lie_self x := Subtype.ext (MalcevRing.lie_self x.val)
  malcev_jacobi x y z := Subtype.ext (MalcevRing.malcev_jacobi x.val y.val z.val)

/-- `MalcevAlgebra` structure on a `SubMalcev`. -/
instance instMalcevAlgebraSubMalcev {B : SubMalcev K M} :
    MalcevAlgebra K B.toSubmodule where
  smul_lie r x y := Subtype.ext (MalcevAlgebra.smul_lie r x.val y.val)
  lie_smul r x y := Subtype.ext (MalcevAlgebra.lie_smul r x.val y.val)

/-- Induced bilinear bracket on the quotient module `M ⧸ I.toSubmodule`. -/
def MalcevIdeal.quotBracket (I : MalcevIdeal K M) :
    (M ⧸ I.toSubmodule) →ₗ[K] (M ⧸ I.toSubmodule) →ₗ[K] (M ⧸ I.toSubmodule) :=
  I.toSubmodule.liftQ
    { toFun := fun x ↦
        I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (bracketBilin K M x)) fun y hy ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact I.lie_mem x y hy
      map_add' := fun x y ↦ by
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨z, rfl⟩ := I.toSubmodule.mkQ_surjective q
        change I.toSubmodule.mkQ ⁅x + y, z⁆ = I.toSubmodule.mkQ ⁅x, z⁆ + I.toSubmodule.mkQ ⁅y, z⁆
        rw [MalcevRing.add_lie, map_add]
      map_smul' := fun r x ↦ by
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨z, rfl⟩ := I.toSubmodule.mkQ_surjective q
        change I.toSubmodule.mkQ ⁅r • x, z⁆ = r • I.toSubmodule.mkQ ⁅x, z⁆
        rw [MalcevAlgebra.smul_lie, map_smul] }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨z, rfl⟩ := I.toSubmodule.mkQ_surjective q
      change I.toSubmodule.mkQ ⁅x, z⁆ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, MalcevRing.lie_skew x z]
      exact I.toSubmodule.neg_mem (I.lie_mem z x hx)

/-- Quotient Malcev algebra `M / I`, wrapped so its `Bracket` instance is scoped cleanly. -/
structure MalcevQuot (I : MalcevIdeal K M) where
  /-- Underlying quotient coset in `M ⧸ I.toSubmodule`. -/
  val : M ⧸ I.toSubmodule

/-- Extensionality for `MalcevQuot`. -/
@[ext]
theorem MalcevQuot.ext {I : MalcevIdeal K M} {x y : MalcevQuot I}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `AddCommGroup` structure on `MalcevQuot I`. -/
instance instAddCommGroupMalcevQuot {I : MalcevIdeal K M} :
    AddCommGroup (MalcevQuot I) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := MalcevQuot.ext (add_assoc x.val y.val z.val)
  zero_add x := MalcevQuot.ext (zero_add x.val)
  add_zero x := MalcevQuot.ext (add_zero x.val)
  nsmul_zero x := MalcevQuot.ext (zero_nsmul x.val)
  nsmul_succ n x := MalcevQuot.ext (succ_nsmul x.val n)
  zsmul_zero' x := MalcevQuot.ext (zero_zsmul x.val)
  zsmul_succ' n x := MalcevQuot.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := MalcevQuot.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := MalcevQuot.ext (neg_add_cancel x.val)
  add_comm x y := MalcevQuot.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := MalcevQuot.ext (sub_eq_add_neg x.val y.val)

/-- `Module K` structure on `MalcevQuot I`. -/
instance instModuleMalcevQuot {I : MalcevIdeal K M} : Module K (MalcevQuot I) where
  smul r x := ⟨r • x.val⟩
  one_smul x := MalcevQuot.ext (one_smul K x.val)
  mul_smul r s x := MalcevQuot.ext (mul_smul r s x.val)
  smul_zero r := MalcevQuot.ext (smul_zero r)
  smul_add r x y := MalcevQuot.ext (smul_add r x.val y.val)
  add_smul r s x := MalcevQuot.ext (add_smul r s x.val)
  zero_smul x := MalcevQuot.ext (zero_smul K x.val)

/-- Linear equivalence between `MalcevQuot I` and the quotient module `M ⧸ I.toSubmodule`. -/
def MalcevQuot.equivQuot (I : MalcevIdeal K M) :
    MalcevQuot I ≃ₗ[K] (M ⧸ I.toSubmodule) where
  toFun := MalcevQuot.val
  invFun := MalcevQuot.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `MalcevQuot I`. -/
instance instFiniteDimensionalMalcevQuot [FiniteDimensional K M] {I : MalcevIdeal K M} :
    FiniteDimensional K (MalcevQuot I) :=
  (MalcevQuot.equivQuot I).symm.finiteDimensional

/-- Canonical linear quotient map `M →ₗ[K] MalcevQuot I`. -/
def MalcevQuot.mkQLin (I : MalcevIdeal K M) : M →ₗ[K] MalcevQuot I :=
  (MalcevQuot.equivQuot I).symm.toLinearMap.comp I.toSubmodule.mkQ

/-- Surjectivity of `MalcevQuot.mkQLin I`. -/
theorem MalcevQuot.mkQLin_surjective (I : MalcevIdeal K M) :
    Function.Surjective (MalcevQuot.mkQLin I) :=
  (MalcevQuot.equivQuot I).symm.surjective.comp I.toSubmodule.mkQ_surjective

/-- Kernel characterization of `MalcevQuot.mkQLin I`. -/
theorem MalcevQuot.mkQLin_eq_zero (I : MalcevIdeal K M) (x : M) :
    MalcevQuot.mkQLin I x = 0 ↔ x ∈ I.toSubmodule := by
  constructor
  · intro h
    have hv : I.toSubmodule.mkQ x = 0 := congrArg MalcevQuot.val h
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp hv
  · intro hx
    exact MalcevQuot.ext ((Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr hx)

/-- Bracket on `MalcevQuot I`. -/
instance instBracketMalcevQuot {I : MalcevIdeal K M} :
    Bracket (MalcevQuot I) (MalcevQuot I) where
  bracket x y := ⟨I.quotBracket x.val y.val⟩

/-- Compatibility of `MalcevQuot.mkQLin I` with the Malcev bracket. -/
theorem MalcevQuot.mkQLin_lie (I : MalcevIdeal K M) (x y : M) :
    ⁅MalcevQuot.mkQLin I x, MalcevQuot.mkQLin I y⁆ = MalcevQuot.mkQLin I ⁅x, y⁆ := by
  rfl

/-- Applying `MalcevQuot.equivQuot I` to `MalcevQuot.mkQLin I x` yields `I.toSubmodule.mkQ x`. -/
theorem MalcevQuot.equivQuot_mkQLin (I : MalcevIdeal K M) (x : M) :
    MalcevQuot.equivQuot I (MalcevQuot.mkQLin I x) = I.toSubmodule.mkQ x := by
  rfl

/-- `MalcevRing` structure on `MalcevQuot I`. -/
instance instMalcevRingMalcevQuot {I : MalcevIdeal K M} : MalcevRing (MalcevQuot I) where
  add_lie x y z := by
    apply MalcevQuot.ext
    change I.quotBracket (x.val + y.val) z.val =
      I.quotBracket x.val z.val + I.quotBracket y.val z.val
    rw [map_add, LinearMap.add_apply]
  lie_add x y z := by
    apply MalcevQuot.ext
    change I.quotBracket x.val (y.val + z.val) =
      I.quotBracket x.val y.val + I.quotBracket x.val z.val
    rw [map_add]
  lie_self x := by
    obtain ⟨a, rfl⟩ := MalcevQuot.mkQLin_surjective I x
    rw [MalcevQuot.mkQLin_lie, MalcevRing.lie_self, map_zero]
  malcev_jacobi x y z := by
    obtain ⟨a, rfl⟩ := MalcevQuot.mkQLin_surjective I x
    obtain ⟨b, rfl⟩ := MalcevQuot.mkQLin_surjective I y
    obtain ⟨c, rfl⟩ := MalcevQuot.mkQLin_surjective I z
    have hJ : ∀ u v w : M,
        malcevJacobian (MalcevQuot.mkQLin I u) (MalcevQuot.mkQLin I v) (MalcevQuot.mkQLin I w) =
          MalcevQuot.mkQLin I (malcevJacobian u v w) := fun u v w ↦ by
      simp only [malcevJacobian_apply, MalcevQuot.mkQLin_lie, map_add]
    rw [MalcevQuot.mkQLin_lie, hJ, hJ, MalcevQuot.mkQLin_lie, MalcevRing.malcev_jacobi]

/-- `MalcevAlgebra K` structure on `MalcevQuot I`. -/
instance instMalcevAlgebraMalcevQuot {I : MalcevIdeal K M} :
    MalcevAlgebra K (MalcevQuot I) where
  smul_lie r x y := by
    apply MalcevQuot.ext
    change I.quotBracket (r • x.val) y.val = r • I.quotBracket x.val y.val
    rw [map_smul, LinearMap.smul_apply]
  lie_smul r x y := by
    apply MalcevQuot.ext
    change I.quotBracket x.val (r • y.val) = r • I.quotBracket x.val y.val
    rw [map_smul]

end IdealSubQuot

section BaseChange

/-- Wrapper for base change `S ⊗[K] MalcevBracketRing M` equipping it with a `MalcevAlgebra S`
structure whose bracket is tensor-product multiplication. -/
structure MalcevBaseChange (K S M : Type*) [Field K] [Field S] [Algebra K S]
    [MalcevRing M] [MalcevAlgebra K M] where
  /-- Underlying tensor product element. -/
  val : S ⊗[K] MalcevBracketRing M

/-- Extensionality for `MalcevBaseChange`. -/
@[ext]
theorem MalcevBaseChange.ext {K S M : Type*} [Field K] [Field S] [Algebra K S]
    [MalcevRing M] [MalcevAlgebra K M] {x y : MalcevBaseChange K S M}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `AddCommGroup` structure on `MalcevBaseChange K S M`. -/
instance instAddCommGroupMalcevBaseChange {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    AddCommGroup (MalcevBaseChange K S M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := MalcevBaseChange.ext (add_assoc x.val y.val z.val)
  zero_add x := MalcevBaseChange.ext (zero_add x.val)
  add_zero x := MalcevBaseChange.ext (add_zero x.val)
  nsmul_zero x := MalcevBaseChange.ext (zero_nsmul x.val)
  nsmul_succ n x := MalcevBaseChange.ext (succ_nsmul x.val n)
  zsmul_zero' x := MalcevBaseChange.ext (zero_zsmul x.val)
  zsmul_succ' n x := MalcevBaseChange.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := MalcevBaseChange.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := MalcevBaseChange.ext (neg_add_cancel x.val)
  add_comm x y := MalcevBaseChange.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := MalcevBaseChange.ext (sub_eq_add_neg x.val y.val)

/-- `Module S` structure on `MalcevBaseChange K S M`. -/
instance instModuleMalcevBaseChange {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    Module S (MalcevBaseChange K S M) where
  smul r x := ⟨r • x.val⟩
  one_smul x := MalcevBaseChange.ext (one_smul S x.val)
  mul_smul r s x := MalcevBaseChange.ext (mul_smul r s x.val)
  smul_zero r := MalcevBaseChange.ext (smul_zero r)
  smul_add r x y := MalcevBaseChange.ext (smul_add r x.val y.val)
  add_smul r s x := MalcevBaseChange.ext (add_smul r s x.val)
  zero_smul x := MalcevBaseChange.ext (zero_smul S x.val)

/-- `S`-linear equivalence between `MalcevBaseChange K S M` and `S ⊗[K] MalcevBracketRing M`. -/
def MalcevBaseChange.equivTensor (K S M : Type*) [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    MalcevBaseChange K S M ≃ₗ[S] (S ⊗[K] MalcevBracketRing M) where
  toFun := MalcevBaseChange.val
  invFun := MalcevBaseChange.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `MalcevBaseChange K S M`. -/
instance instFiniteDimensionalMalcevBaseChange {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M] :
    FiniteDimensional S (MalcevBaseChange K S M) := by
  let : FiniteDimensional K (MalcevBracketRing M) := ‹FiniteDimensional K M›
  exact (MalcevBaseChange.equivTensor K S M).symm.finiteDimensional

/-- Bracket on `MalcevBaseChange K S M`. -/
instance instBracketMalcevBaseChange {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    Bracket (MalcevBaseChange K S M) (MalcevBaseChange K S M) where
  bracket x y := ⟨x.val * y.val⟩

/-- Compatibility of `MalcevBaseChange.equivTensor` with multiplication and bracket. -/
theorem MalcevBaseChange.equivTensor_lie {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] (x y : MalcevBaseChange K S M) :
    MalcevBaseChange.equivTensor K S M ⁅x, y⁆ =
      MalcevBaseChange.equivTensor K S M x * MalcevBaseChange.equivTensor K S M y := by
  rfl

private theorem malcevBaseChange_mul_add_swap {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M]
    (x y : S ⊗[K] MalcevBracketRing M) : x * y + y * x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul s₁ a₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul s₂ a₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm s₂ s₁, ← TensorProduct.tmul_add]
      have h0 : a₁ * a₂ + a₂ * a₁ = 0 := by
        change MalcevBracketRing.of (⁅MalcevBracketRing.toMalcev a₁,
          MalcevBracketRing.toMalcev a₂⁆ + ⁅MalcevBracketRing.toMalcev a₂,
          MalcevBracketRing.toMalcev a₁⁆) = 0
        rw [MalcevRing.lie_add_swap]; rfl
      rw [h0, TensorProduct.tmul_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, add_mul]
      calc s₁ ⊗ₜ[K] a₁ * y₁ + s₁ ⊗ₜ[K] a₁ * y₂ + (y₁ * s₁ ⊗ₜ[K] a₁ + y₂ * s₁ ⊗ₜ[K] a₁)
          = (s₁ ⊗ₜ[K] a₁ * y₁ + y₁ * s₁ ⊗ₜ[K] a₁) +
              (s₁ ⊗ₜ[K] a₁ * y₂ + y₂ * s₁ ⊗ₜ[K] a₁) := by abel
        _ = 0 := by rw [hy₁, hy₂, add_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, mul_add]
    calc x₁ * y + x₂ * y + (y * x₁ + y * x₂)
        = (x₁ * y + y * x₁) + (x₂ * y + y * x₂) := by abel
      _ = 0 := by rw [hx₁, hx₂, add_zero]

private theorem malcevBaseChange_mul_self {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M]
    (x : S ⊗[K] MalcevBracketRing M) : x * x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have h0 : a * a = 0 := by
      change MalcevBracketRing.of ⁅MalcevBracketRing.toMalcev a,
        MalcevBracketRing.toMalcev a⁆ = 0
      rw [MalcevRing.lie_self]; rfl
    rw [h0, TensorProduct.tmul_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, mul_add, mul_add, hx₁, hx₂, zero_add, add_zero,
      malcevBaseChange_mul_add_swap]

private def mulJac {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) : A :=
  (x * y) * z + (y * z) * x + (z * x) * y

private def mulLinMalcev {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₂ y z : A) : A :=
  mulJac x₁ y (x₂ * z) + mulJac x₂ y (x₁ * z) - mulJac x₁ y z * x₂ - mulJac x₂ y z * x₁

private theorem mulLinMalcev_eq_zero_baseChange {K S M : Type*} [Field K] [Field S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M]
    (x₁ x₂ y z : S ⊗[K] MalcevBracketRing M) :
    mulLinMalcev x₁ x₂ y z = 0 := by
  have hadd1 : ∀ a b c d e : S ⊗[K] MalcevBracketRing M,
      mulLinMalcev (a + b) c d e = mulLinMalcev a c d e + mulLinMalcev b c d e := by
    intro a b c d e; simp only [mulLinMalcev, mulJac, add_mul, mul_add]; abel
  have hadd2 : ∀ a b c d e : S ⊗[K] MalcevBracketRing M,
      mulLinMalcev a (b + c) d e = mulLinMalcev a b d e + mulLinMalcev a c d e := by
    intro a b c d e; simp only [mulLinMalcev, mulJac, add_mul, mul_add]; abel
  have hadd3 : ∀ a b c d e : S ⊗[K] MalcevBracketRing M,
      mulLinMalcev a b (c + d) e = mulLinMalcev a b c e + mulLinMalcev a b d e := by
    intro a b c d e; simp only [mulLinMalcev, mulJac, add_mul, mul_add]; abel
  have hadd4 : ∀ a b c d e : S ⊗[K] MalcevBracketRing M,
      mulLinMalcev a b c (d + e) = mulLinMalcev a b c d + mulLinMalcev a b c e := by
    intro a b c d e; simp only [mulLinMalcev, mulJac, add_mul, mul_add]; abel
  induction x₁ using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => rw [hadd1, hu₁, hu₂, add_zero]
  | tmul s₁ a₁ =>
    induction x₂ using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => rw [hadd2, hu₁, hu₂, add_zero]
    | tmul s₂ a₂ =>
      induction y using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => rw [hadd3, hu₁, hu₂, add_zero]
      | tmul s₃ a₃ =>
        induction z using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ => rw [hadd4, hu₁, hu₂, add_zero]
        | tmul s₄ a₄ =>
          have hJac : ∀ (p q r : S) (u v w : MalcevBracketRing M),
              mulJac (p ⊗ₜ[K] u) (q ⊗ₜ[K] v) (r ⊗ₜ[K] w) =
                (p * q * r) ⊗ₜ[K] mulJac u v w := fun p q r u v w ↦ by
            simp only [mulJac, Algebra.TensorProduct.tmul_mul_tmul]
            have h1 : q * r * p = p * q * r := by ring
            have h2 : r * p * q = p * q * r := by ring
            rw [h1, h2, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
          simp only [mulLinMalcev, Algebra.TensorProduct.tmul_mul_tmul, hJac]
          have hs1 : s₁ * s₃ * (s₂ * s₄) = s₁ * s₂ * s₃ * s₄ := by ring
          have hs2 : s₂ * s₃ * (s₁ * s₄) = s₁ * s₂ * s₃ * s₄ := by ring
          have hs3 : s₁ * s₃ * s₄ * s₂ = s₁ * s₂ * s₃ * s₄ := by ring
          have hs4 : s₂ * s₃ * s₄ * s₁ = s₁ * s₂ * s₃ * s₄ := by ring
          rw [hs1, hs2, hs3, hs4, ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub,
            ← TensorProduct.tmul_sub]
          have hM : mulLinMalcev a₁ a₂ a₃ a₄ = 0 := by
            let m₁ := MalcevBracketRing.toMalcev a₁
            let m₂ := MalcevBracketRing.toMalcev a₂
            let m₃ := MalcevBracketRing.toMalcev a₃
            let m₄ := MalcevBracketRing.toMalcev a₄
            have hsum := sub_eq_zero.mpr (MalcevRing.malcev_jacobi (m₁ + m₂) m₃ m₄)
            have hm1 := sub_eq_zero.mpr (MalcevRing.malcev_jacobi m₁ m₃ m₄)
            have hm2 := sub_eq_zero.mpr (MalcevRing.malcev_jacobi m₂ m₃ m₄)
            rw [MalcevRing.add_lie, MalcevRing.malcevJacobian_add_left,
              MalcevRing.malcevJacobian_add_right, MalcevRing.malcevJacobian_add_right,
              MalcevRing.malcevJacobian_add_left, MalcevRing.add_lie, MalcevRing.lie_add,
              MalcevRing.lie_add] at hsum
            change MalcevBracketRing.of (malcevJacobian m₁ m₃ ⁅m₂, m₄⁆ +
              malcevJacobian m₂ m₃ ⁅m₁, m₄⁆ - ⁅malcevJacobian m₁ m₃ m₄, m₂⁆ -
              ⁅malcevJacobian m₂ m₃ m₄, m₁⁆) = 0
            have hlin : malcevJacobian m₁ m₃ ⁅m₂, m₄⁆ + malcevJacobian m₂ m₃ ⁅m₁, m₄⁆ -
                ⁅malcevJacobian m₁ m₃ m₄, m₂⁆ - ⁅malcevJacobian m₂ m₃ m₄, m₁⁆ =
                (malcevJacobian m₁ m₃ ⁅m₁, m₄⁆ + malcevJacobian m₁ m₃ ⁅m₂, m₄⁆ +
                  (malcevJacobian m₂ m₃ ⁅m₁, m₄⁆ + malcevJacobian m₂ m₃ ⁅m₂, m₄⁆) -
                  (⁅malcevJacobian m₁ m₃ m₄, m₁⁆ + ⁅malcevJacobian m₁ m₃ m₄, m₂⁆ +
                    (⁅malcevJacobian m₂ m₃ m₄, m₁⁆ + ⁅malcevJacobian m₂ m₃ m₄, m₂⁆))) -
                (malcevJacobian m₁ m₃ ⁅m₁, m₄⁆ - ⁅malcevJacobian m₁ m₃ m₄, m₁⁆) -
                (malcevJacobian m₂ m₃ ⁅m₂, m₄⁆ - ⁅malcevJacobian m₂ m₃ m₄, m₂⁆) := by abel
            rw [hlin, hsum, hm1, hm2, sub_zero, sub_zero]; rfl
          change (s₁ * s₂ * s₃ * s₄) ⊗ₜ[K] mulLinMalcev a₁ a₂ a₃ a₄ = 0
          rw [hM, TensorProduct.tmul_zero]

/-- `MalcevRing` structure on `MalcevBaseChange K S M` when `CharZero S`. -/
instance instMalcevRingMalcevBaseChange {K S M : Type*} [Field K] [Field S] [CharZero S]
    [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    MalcevRing (MalcevBaseChange K S M) where
  add_lie x y z := MalcevBaseChange.ext (add_mul x.val y.val z.val)
  lie_add x y z := MalcevBaseChange.ext (mul_add x.val y.val z.val)
  lie_self x := by exact MalcevBaseChange.ext (malcevBaseChange_mul_self x.val)
  malcev_jacobi x y z := by
    apply MalcevBaseChange.ext
    change mulJac x.val y.val (x.val * z.val) = mulJac x.val y.val z.val * x.val
    have hlin := mulLinMalcev_eq_zero_baseChange x.val x.val y.val z.val
    have h2 : (2 : S) • (mulJac x.val y.val (x.val * z.val) -
        mulJac x.val y.val z.val * x.val) = 0 := by
      have heq : (2 : S) • (mulJac x.val y.val (x.val * z.val) -
          mulJac x.val y.val z.val * x.val) = mulLinMalcev x.val x.val y.val z.val := by
        rw [two_smul, mulLinMalcev]; abel
      rw [heq, hlin]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- `MalcevAlgebra S` structure on `MalcevBaseChange K S M` when `CharZero S`. -/
instance instMalcevAlgebraMalcevBaseChange {K S M : Type*} [Field K] [Field S]
    [CharZero S] [Algebra K S] [MalcevRing M] [MalcevAlgebra K M] :
    MalcevAlgebra S (MalcevBaseChange K S M) where
  smul_lie r x y := MalcevBaseChange.ext (smul_mul_assoc r x.val y.val)
  lie_smul r x y := MalcevBaseChange.ext (mul_smul_comm r x.val y.val)

end BaseChange

/-! ### 2. Multiplication Lie algebra $\mathcal{L}(M) = L(M) + D(M, M)$ -/

/-- Predicate that an endomorphism `D : Module.End K M` is a derivation of the Malcev bracket. -/
@[expose] def IsDer {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (D : Module.End K M) : Prop :=
  ∀ x y : M, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆

section MulLieAlg

variable (K : Type*) (M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M]

/-- Left multiplication operator `mulL K M x : y ↦ ⁅x, y⁆` as an element of `Module.End K M`. -/
def mulL : M →ₗ[K] Module.End K M := bracketBilin K M

/-- Evaluation formula for `mulL`. -/
@[simp]
theorem mulL_apply (x y : M) : mulL K M x y = ⁅x, y⁆ := by rfl

/-- Sagle's inner derivation `innerD K M a b : z ↦ ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆`. -/
def innerD (a b : M) : Module.End K M where
  toFun z := ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆
  map_add' x y := by simp only [MalcevRing.lie_add]; abel
  map_smul' r x := by simp only [MalcevAlgebra.lie_smul, RingHom.id_apply, smul_add, smul_sub]

/-- Evaluation formula for `innerD`. -/
@[simp]
theorem innerD_apply (a b z : M) :
    innerD K M a b z = ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆ := by rfl

/-- In characteristic zero, Sagle's operator `innerD K M a b` is a derivation of `M`. -/
theorem innerD_isDer [CharZero K] (a b : M) : IsDer (innerD K M a b) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hmem := MalcevAlgebra.sagleInnerDer_mem_derivationLieAlgebra_of_invertible_two K a b
  rw [TauCeti.mem_derivationLieAlgebra] at hmem
  intro x y
  exact hmem (MalcevBracketRing.of x) (MalcevBracketRing.of y)

/-- Commutator identity `[L_a, L_b] = D_{a, b} - L_{[a, b]}`. -/
theorem lie_mulL_mulL (a b : M) :
    ⁅mulL K M a, mulL K M b⁆ = innerD K M a b - mulL K M ⁅a, b⁆ := by
  ext z
  change ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ = (⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆) - ⁅⁅a, b⁆, z⁆
  abel

/-- Expression of `innerD K M a b` as `[L_a, L_b] + L_{[a, b]}`. -/
theorem innerD_eq_lie_add (a b : M) :
    innerD K M a b = ⁅mulL K M a, mulL K M b⁆ + mulL K M ⁅a, b⁆ := by
  rw [lie_mulL_mulL, sub_add_cancel]

end MulLieAlg

/-- Commutator of a derivation with a left multiplication operator. -/
theorem lie_isDer_mulL {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {D : Module.End K M} (hD : IsDer D) (c : M) :
    ⁅D, mulL K M c⁆ = mulL K M (D c) := by
  ext z
  change D ⁅c, z⁆ - ⁅c, D z⁆ = ⁅D c, z⁆
  rw [hD c z, add_sub_cancel_right]

/-- Commutator of a derivation with an inner derivation `innerD K M a b`. -/
theorem lie_isDer_innerD {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {D : Module.End K M} (hD : IsDer D) (a b : M) :
    ⁅D, innerD K M a b⁆ = innerD K M (D a) b + innerD K M a (D b) := by
  ext z
  change D (⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆) -
      (⁅a, ⁅b, D z⁆⁆ - ⁅b, ⁅a, D z⁆⁆ + ⁅⁅a, b⁆, D z⁆) =
      (⁅D a, ⁅b, z⁆⁆ - ⁅b, ⁅D a, z⁆⁆ + ⁅⁅D a, b⁆, z⁆) +
      (⁅a, ⁅D b, z⁆⁆ - ⁅D b, ⁅a, z⁆⁆ + ⁅⁅a, D b⁆, z⁆)
  rw [map_add, map_sub, hD, hD, hD, hD, hD, hD,
    MalcevRing.lie_add, MalcevRing.lie_add, MalcevRing.add_lie]
  abel

section MulLieAlg

variable (K : Type*) (M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M]

/-- Skew-symmetry of `innerD K M a b` in `(a, b)`. -/
theorem innerD_skew (a b : M) : innerD K M a b = -innerD K M b a := by
  ext z
  simp only [innerD_apply, LinearMap.neg_apply, MalcevRing.lie_skew a b, MalcevRing.neg_lie]
  abel

/-- Additivity of `innerD K M a b` in the first argument. -/
theorem innerD_add_left (a₁ a₂ b : M) :
    innerD K M (a₁ + a₂) b = innerD K M a₁ b + innerD K M a₂ b := by
  ext z
  simp only [innerD_apply, LinearMap.add_apply, MalcevRing.add_lie, MalcevRing.lie_add]
  abel

/-- Scalar linearity of `innerD K M a b` in the first argument. -/
theorem innerD_smul_left (r : K) (a b : M) :
    innerD K M (r • a) b = r • innerD K M a b := by
  ext z
  simp only [innerD_apply, LinearMap.smul_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul,
    smul_add, smul_sub]

/-- The multiplication Lie algebra $\mathcal{L}(M) = \mathrm{lieSpan}_K(L(M))$. -/
def mulLieAlg : LieSubalgebra K (Module.End K M) :=
  LieSubalgebra.lieSpan K (Module.End K M) (Set.range (mulL K M))

/-- Definitional characterization of `mulLieAlg K M` as a Lie span. -/
theorem mulLieAlg_eq_lieSpan :
    mulLieAlg K M = LieSubalgebra.lieSpan K (Module.End K M) (Set.range (mulL K M)) := by
  rfl

/-- Every left multiplication `mulL K M x` lies in `mulLieAlg K M`. -/
theorem mulL_mem_mulLieAlg (x : M) : mulL K M x ∈ mulLieAlg K M :=
  LieSubalgebra.subset_lieSpan ⟨x, rfl⟩

/-- Every inner derivation `innerD K M a b` lies in `mulLieAlg K M`. -/
theorem innerD_mem_mulLieAlg (a b : M) : innerD K M a b ∈ mulLieAlg K M := by
  rw [innerD_eq_lie_add]
  exact add_mem (LieSubalgebra.lie_mem _ (mulL_mem_mulLieAlg K M a) (mulL_mem_mulLieAlg K M b))
    (mulL_mem_mulLieAlg K M ⁅a, b⁆)

/-- The subspace of inner derivations $D(M, M) = \mathrm{span}_K \{D_{a, b}\}$. -/
def innerDerSubmodule : Submodule K (Module.End K M) :=
  Submodule.span K {T | ∃ a b : M, T = innerD K M a b}

/-- Definitional characterization of `innerDerSubmodule K M` as a linear span. -/
theorem innerDerSubmodule_eq_span :
    innerDerSubmodule K M = Submodule.span K {T | ∃ a b : M, T = innerD K M a b} := by
  rfl

/-- Every element of `innerDerSubmodule K M` is a derivation of `M` in characteristic zero. -/
theorem isDer_of_mem_innerDerSubmodule [CharZero K] {T : Module.End K M}
    (hT : T ∈ innerDerSubmodule K M) : IsDer T := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨a, b, rfl⟩
    exact innerD_isDer K M a b
  · intro x y; simp
  · intro u v _ _ hu hv x y
    change u ⁅x, y⁆ + v ⁅x, y⁆ = ⁅u x + v x, y⁆ + ⁅x, u y + v y⁆
    rw [hu x y, hv x y, MalcevRing.add_lie, MalcevRing.lie_add]; abel
  · intro r u _ hu x y
    change r • u ⁅x, y⁆ = ⁅r • u x, y⁆ + ⁅x, r • u y⁆
    rw [hu x y, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, smul_add]

/-- Every element of `mulLieAlg K M` lies in `L(M) + D(M, M)`. -/
theorem mulLieAlg_le_mulL_sup_innerDer [CharZero K] :
    (mulLieAlg K M).toSubmodule ≤ (mulL K M).range ⊔ innerDerSubmodule K M := by
  let S : LieSubalgebra K (Module.End K M) :=
    { toSubmodule := (mulL K M).range ⊔ innerDerSubmodule K M
      lie_mem' := by
        intro T₁ T₂ h₁ h₂
        change T₁ ∈ (mulL K M).range ⊔ innerDerSubmodule K M at h₁
        change T₂ ∈ (mulL K M).range ⊔ innerDerSubmodule K M at h₂
        change ⁅T₁, T₂⁆ ∈ (mulL K M).range ⊔ innerDerSubmodule K M
        rw [Submodule.mem_sup] at h₁ h₂
        obtain ⟨_, ⟨a, rfl⟩, D₁, hD₁, rfl⟩ := h₁
        obtain ⟨_, ⟨b, rfl⟩, D₂, hD₂, rfl⟩ := h₂
        have hD₁_der := isDer_of_mem_innerDerSubmodule K M hD₁
        have hD₂_der := isDer_of_mem_innerDerSubmodule K M hD₂
        rw [add_lie, lie_add, lie_add]
        refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
        · rw [lie_mulL_mulL]
          exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, rfl⟩))
            (Submodule.mem_sup_left ⟨⁅a, b⁆, rfl⟩)
        · rw [← lie_skew (mulL K M a) D₂, lie_isDer_mulL hD₂_der a]
          exact neg_mem (Submodule.mem_sup_left ⟨D₂ a, rfl⟩)
        · rw [lie_isDer_mulL hD₁_der b]
          exact Submodule.mem_sup_left ⟨D₁ b, rfl⟩
        · refine Submodule.span_induction ?_ ?_ ?_ ?_ hD₂
          · rintro _ ⟨c, d, rfl⟩
            rw [lie_isDer_innerD hD₁_der c d]
            exact add_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨D₁ c, d, rfl⟩))
              (Submodule.mem_sup_right (Submodule.subset_span ⟨c, D₁ d, rfl⟩))
          · rw [lie_zero]; exact zero_mem _
          · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
          · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu }
  have hle : mulLieAlg K M ≤ S := by
    rw [mulLieAlg, LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup_left ⟨x, rfl⟩
  exact hle

/-- Decomposition of an element of `mulLieAlg K M` as `mulL K M a + D` with `D ∈ D(M, M)`. -/
theorem exists_mulL_add_innerDer [CharZero K] {T : Module.End K M}
    (hT : T ∈ mulLieAlg K M) :
    ∃ (a : M) (D : Module.End K M), D ∈ innerDerSubmodule K M ∧ T = mulL K M a + D := by
  have h := mulLieAlg_le_mulL_sup_innerDer K M hT
  rw [Submodule.mem_sup] at h
  obtain ⟨_, ⟨a, rfl⟩, D, hD, rfl⟩ := h
  exact ⟨a, D, hD, rfl⟩

end MulLieAlg

/-! ### 3. Abelian ideal theorem and solvability of $\mathcal{L}(M)$ from ideal chains -/

section AbelianIdealAndChains

/-- Center of a Malcev ideal `I`, as a submodule of `M`. -/
private def idealCenter {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (I : MalcevIdeal K M) : Submodule K M where
  carrier := {z : M | z ∈ I.toSubmodule ∧ ∀ x ∈ I.toSubmodule, ⁅z, x⁆ = 0}
  zero_mem' := ⟨I.toSubmodule.zero_mem, fun x _ ↦ MalcevRing.zero_lie x⟩
  add_mem' {a b} ha hb := ⟨I.toSubmodule.add_mem ha.1 hb.1, fun x hx ↦ by
    rw [MalcevRing.add_lie, ha.2 x hx, hb.2 x hx, add_zero]⟩
  smul_mem' r {a} ha := ⟨I.toSubmodule.smul_mem r ha.1, fun x hx ↦ by
    rw [MalcevAlgebra.smul_lie, ha.2 x hx, smul_zero]⟩

private theorem idealCenter_ne_bot_of_isNilpotent {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] (I : MalcevIdeal K M) (hI_ne : I.toSubmodule ≠ ⊥)
    (hnil : NonAssocAlgebra.IsNilpotent K (MalcevBracketRing I.toSubMalcev.toSubmodule)) :
    idealCenter I ≠ ⊥ := by
  let B := I.toSubMalcev.toSubmodule
  obtain ⟨n, hn1, hn0⟩ := hnil
  have hpow1 : NonAssocAlgebra.lowerPower K (MalcevBracketRing B) 1 ≠ ⊥ := by
    rw [NonAssocAlgebra.lowerPower_one]
    intro htop
    apply hI_ne
    rw [eq_bot_iff]
    intro x hx
    have hmem : MalcevBracketRing.of (⟨x, hx⟩ : B) ∈ (⊥ : Submodule K (MalcevBracketRing B)) :=
      htop ▸ Submodule.mem_top
    have h0 : MalcevBracketRing.of (⟨x, hx⟩ : B) = 0 := (Submodule.mem_bot K).mp hmem
    exact congrArg Subtype.val (congrArg MalcevBracketRing.toMalcev h0)
  have hex : ∃ m : ℕ, 1 ≤ m ∧
      NonAssocAlgebra.lowerPower K (MalcevBracketRing B) m ≠ ⊥ ∧
      NonAssocAlgebra.lowerPower K (MalcevBracketRing B) (m + 1) = ⊥ := by
    have haux : ∀ k : ℕ,
        NonAssocAlgebra.lowerPower K (MalcevBracketRing B) (k + 1) = ⊥ →
        ∃ m : ℕ, 1 ≤ m ∧
          NonAssocAlgebra.lowerPower K (MalcevBracketRing B) m ≠ ⊥ ∧
          NonAssocAlgebra.lowerPower K (MalcevBracketRing B) (m + 1) = ⊥ := by
      intro k
      induction k with
      | zero => intro h0; exact absurd h0 hpow1
      | succ k ih =>
        intro hk1
        by_cases hk : NonAssocAlgebra.lowerPower K (MalcevBracketRing B) (k + 1) = ⊥
        · exact ih hk
        · exact ⟨k + 1, by omega, hk, hk1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact haux k hn0
  obtain ⟨m, hm1, hm_ne, hm1_eq⟩ := hex
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
  intro hbot
  have hz_center : (MalcevBracketRing.toMalcev z).val ∈ idealCenter I := by
    refine ⟨(MalcevBracketRing.toMalcev z).property, fun x hx ↦ ?_⟩
    have hprod_mem : z * MalcevBracketRing.of (⟨x, hx⟩ : B) ∈
        NonAssocAlgebra.lowerPower K (MalcevBracketRing B) (m + 1) := by
      have hm2 : 2 ≤ m + 1 := by omega
      rw [NonAssocAlgebra.lowerPower_eq_iSup K (MalcevBracketRing B) hm2]
      refine Submodule.mem_iSup_of_mem m ?_
      refine Submodule.mem_iSup_of_mem (Finset.mem_Ico.mpr ⟨hm1, by omega⟩) ?_
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub, NonAssocAlgebra.lowerPower_one]
      exact NonAssocAlgebra.mul_mem_mulSubmodule hz_mem Submodule.mem_top
    rw [hm1_eq, Submodule.mem_bot] at hprod_mem
    exact congrArg Subtype.val (congrArg MalcevBracketRing.toMalcev hprod_mem)
  rw [hbot, Submodule.mem_bot] at hz_center
  exact hz_ne (Subtype.ext hz_center)

/-- Every nonzero nilpotent ideal `I` of a Malcev algebra `M` over a field of characteristic zero
contains a nonzero abelian ideal `A ≤ I` of `M`. -/
theorem exists_nonzero_abelian_ideal_of_nilpotent_ideal {K M : Type*} [Field K]
    [CharZero K] [MalcevRing M] [MalcevAlgebra K M] (I : MalcevIdeal K M)
    (hI_ne : I.toSubmodule ≠ ⊥)
    (hnil : NonAssocAlgebra.IsNilpotent K (MalcevBracketRing I.toSubMalcev.toSubmodule)) :
    ∃ A : MalcevIdeal K M, A.toSubmodule ≠ ⊥ ∧ A.toSubmodule ≤ I.toSubmodule ∧
      ∀ x ∈ A.toSubmodule, ∀ y ∈ A.toSubmodule, ⁅x, y⁆ = 0 := by
  let Z := idealCenter I
  have hZ_ne : Z ≠ ⊥ := idealCenter_ne_bot_of_isNilpotent I hI_ne hnil
  have hZ_le : Z ≤ I.toSubmodule := fun z hz ↦ hz.1
  let W : Submodule K M :=
    Submodule.span K {w : M | ∃ z ∈ Z, ∃ m : M, ∃ x ∈ I.toSubmodule, w = ⁅⁅z, m⁆, x⁆}
  have hD_xm_z : ∀ {z : M}, z ∈ Z → ∀ m : M, ∀ {x : M}, x ∈ I.toSubmodule →
      innerD K M x m z = ⁅⁅z, m⁆, x⁆ := by
    intro z hz m x hx
    rw [innerD_apply, MalcevRing.lie_skew x z, hz.2 x hx, neg_zero, MalcevRing.lie_zero, sub_zero]
    have hxm : ⁅x, m⁆ ∈ I.toSubmodule := I.lie_mem_right hx m
    rw [MalcevRing.lie_skew ⁅x, m⁆ z, hz.2 ⁅x, m⁆ hxm, neg_zero, add_zero,
      MalcevRing.lie_skew m z, MalcevRing.lie_neg, MalcevRing.lie_skew x ⁅z, m⁆, neg_neg]
  have hD_zm_y : ∀ {z : M}, z ∈ Z → ∀ m : M, ∀ {y : M}, y ∈ I.toSubmodule →
      innerD K M z m y = ⁅⁅z, m⁆, y⁆ := by
    intro z hz m y hy
    rw [innerD_apply, hz.2 ⁅m, y⁆ (I.lie_mem m y hy), hz.2 y hy, MalcevRing.lie_zero,
      sub_zero, zero_add]
  have hW_le_Z : W ≤ Z := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, m, x, hx, rfl⟩
    rw [← hD_xm_z hz m hx]
    refine ⟨I.sagleInnerEnd_mem x m hz.1, fun y hy ↦ ?_⟩
    have hder := innerD_isDer K M x m z y
    rw [hz.2 y hy, map_zero, hz.2 (innerD K M x m y) (I.sagleInnerEnd_mem x m hy),
      add_zero] at hder
    exact hder.symm
  have h2a : ∀ {z : M}, z ∈ Z → ∀ {x : M}, x ∈ I.toSubmodule → ∀ m : M,
      ⁅⁅⁅z, m⁆, x⁆, m⁆ ∈ W := by
    intro z hz x hx m
    have hJ : ∀ {y : M}, y ∈ I.toSubmodule → malcevJacobian m z y = -⁅⁅z, m⁆, y⁆ := by
      intro y hy
      rw [malcevJacobian_apply, hz.2 y hy, MalcevRing.zero_lie, add_zero,
        MalcevRing.lie_skew ⁅y, m⁆ z, hz.2 ⁅y, m⁆ (I.lie_mem_right hy m), neg_zero, add_zero,
        MalcevRing.lie_skew m z, MalcevRing.neg_lie]
    have hm := MalcevRing.malcev_jacobi m z x
    rw [hJ (I.lie_mem m x hx), hJ hx, MalcevRing.neg_lie] at hm
    have heq : ⁅⁅⁅z, m⁆, x⁆, m⁆ = ⁅⁅z, m⁆, ⁅m, x⁆⁆ := neg_injective hm.symm
    rw [heq]
    exact Submodule.subset_span ⟨z, hz, m, ⁅m, x⁆, I.lie_mem m x hx, rfl⟩
  have h2b : ∀ {z : M}, z ∈ Z → ∀ {x : M}, x ∈ I.toSubmodule → ∀ m n : M,
      ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅⁅z, n⁆, x⁆, m⁆ ∈ W := by
    intro z hz x hx m n
    have hsum := h2a hz hx (m + n)
    have hm := h2a hz hx m
    have hn := h2a hz hx n
    have hsub : ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅⁅z, n⁆, x⁆, m⁆ =
        ⁅⁅⁅z, m + n⁆, x⁆, m + n⁆ - ⁅⁅⁅z, m⁆, x⁆, m⁆ - ⁅⁅⁅z, n⁆, x⁆, n⁆ := by
      simp only [MalcevRing.lie_add, MalcevRing.add_lie]; abel
    rw [hsub]
    exact W.sub_mem (W.sub_mem hsum hm) hn
  have h2c : ∀ {z : M}, z ∈ Z → ∀ {x : M}, x ∈ I.toSubmodule → ∀ m n : M,
      ⁅⁅n, ⁅z, m⁆⁆, x⁆ ∈ W := by
    intro z hz x hx m n
    have hder := innerD_isDer K M n x z m
    have h1 : innerD K M n x z = -⁅⁅z, n⁆, x⁆ := by
      rw [innerD_skew K M n x, LinearMap.neg_apply, hD_xm_z hz n hx]
    have h2 : ⁅z, innerD K M n x m⁆ = 0 :=
      hz.2 _ (by
        rw [innerD_skew K M n x, LinearMap.neg_apply]
        exact I.toSubmodule.neg_mem (I.sagleInnerEnd_mem_of_left hx n m))
    rw [h1, MalcevRing.neg_lie, h2, add_zero] at hder
    have hdef : innerD K M n x ⁅z, m⁆ =
        ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅n, ⁅z, m⁆⁆, x⁆ + ⁅⁅n, x⁆, ⁅z, m⁆⁆ := by
      rw [innerD_apply, MalcevRing.lie_skew x ⁅z, m⁆, MalcevRing.lie_neg,
        MalcevRing.lie_skew n ⁅⁅z, m⁆, x⁆, neg_neg, MalcevRing.lie_skew x ⁅n, ⁅z, m⁆⁆,
        sub_neg_eq_add]
    have heq : ⁅⁅n, ⁅z, m⁆⁆, x⁆ =
        -(⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅⁅z, n⁆, x⁆, m⁆) + ⁅⁅z, m⁆, ⁅n, x⁆⁆ := by
      have h3 : ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅n, ⁅z, m⁆⁆, x⁆ + ⁅⁅n, x⁆, ⁅z, m⁆⁆ = -⁅⁅⁅z, n⁆, x⁆, m⁆ :=
        hdef.symm.trans hder
      rw [MalcevRing.lie_skew ⁅n, x⁆ ⁅z, m⁆] at h3
      have h4 := congrArg (· - ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅z, m⁆, ⁅n, x⁆⁆) h3
      have hl : ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅n, ⁅z, m⁆⁆, x⁆ + -⁅⁅z, m⁆, ⁅n, x⁆⁆ -
          ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅z, m⁆, ⁅n, x⁆⁆ = ⁅⁅n, ⁅z, m⁆⁆, x⁆ := by abel
      have hr : -⁅⁅⁅z, n⁆, x⁆, m⁆ - ⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅z, m⁆, ⁅n, x⁆⁆ =
          -(⁅⁅⁅z, m⁆, x⁆, n⁆ + ⁅⁅⁅z, n⁆, x⁆, m⁆) + ⁅⁅z, m⁆, ⁅n, x⁆⁆ := by abel
      rw [hl, hr] at h4
      exact h4
    rw [heq]
    exact W.add_mem (W.neg_mem (h2b hz hx m n))
      (Submodule.subset_span ⟨z, hz, m, ⁅n, x⁆, I.lie_mem n x hx, rfl⟩)
  have h2d : ∀ {z : M}, z ∈ Z → ∀ {x : M}, x ∈ I.toSubmodule → ∀ m n : M,
      ⁅⁅⁅z, m⁆, x⁆, n⁆ ∈ W := by
    intro z hz x hx m n
    have hder := innerD_isDer K M z m x n
    have hL : innerD K M z m ⁅x, n⁆ = ⁅⁅z, m⁆, ⁅x, n⁆⁆ :=
      hD_zm_y hz m (I.lie_mem_right hx n)
    have hR1 : ⁅innerD K M z m x, n⁆ = ⁅⁅⁅z, m⁆, x⁆, n⁆ := by rw [hD_zm_y hz m hx]
    have hR2 : ⁅x, innerD K M z m n⁆ ∈ W := by
      rw [innerD_apply, MalcevRing.lie_add, MalcevRing.lie_sub]
      have t1 : ⁅x, ⁅z, ⁅m, n⁆⁆⁆ ∈ W := by
        rw [MalcevRing.lie_skew x ⁅z, ⁅m, n⁆⁆]
        exact W.neg_mem (Submodule.subset_span ⟨z, hz, ⁅m, n⁆, x, hx, rfl⟩)
      have t2 : ⁅x, ⁅m, ⁅z, n⁆⁆⁆ ∈ W := by
        rw [MalcevRing.lie_skew x ⁅m, ⁅z, n⁆⁆]
        exact W.neg_mem (h2c hz hx n m)
      have t3 : ⁅x, ⁅⁅z, m⁆, n⁆⁆ ∈ W := by
        rw [MalcevRing.lie_skew ⁅z, m⁆ n, MalcevRing.lie_neg, MalcevRing.lie_skew x ⁅n, ⁅z, m⁆⁆,
          neg_neg]
        exact h2c hz hx m n
      exact W.add_mem (W.sub_mem t1 t2) t3
    have heq : ⁅⁅⁅z, m⁆, x⁆, n⁆ = ⁅⁅z, m⁆, ⁅x, n⁆⁆ - ⁅x, innerD K M z m n⁆ := by
      rw [hL, hR1] at hder
      exact eq_sub_of_add_eq hder.symm
    rw [heq]
    exact W.sub_mem (Submodule.subset_span ⟨z, hz, m, ⁅x, n⁆, I.lie_mem_right hx n, rfl⟩) hR2
  by_cases hW : W = ⊥
  · refine ⟨⟨Z, fun m z hz ↦ ?_⟩, hZ_ne, hZ_le, fun x hx y hy ↦ hx.2 y (hZ_le hy)⟩
    refine ⟨I.lie_mem m z hz.1, fun x hx ↦ ?_⟩
    have hmem : ⁅⁅z, m⁆, x⁆ ∈ W := Submodule.subset_span ⟨z, hz, m, x, hx, rfl⟩
    rw [hW, Submodule.mem_bot] at hmem
    rw [MalcevRing.lie_skew m z, MalcevRing.neg_lie, hmem, neg_zero]
  · refine ⟨⟨W, fun n w hw ↦ ?_⟩, hW, hW_le_Z.trans hZ_le,
      fun x hx y hy ↦ (hW_le_Z hx).2 y (hZ_le (hW_le_Z hy))⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨z, hz, m, x, hx, rfl⟩
      rw [MalcevRing.lie_skew n ⁅⁅z, m⁆, x⁆]
      exact W.neg_mem (h2d hz hx m n)
    · rw [MalcevRing.lie_zero]; exact W.zero_mem
    · intro u v _ _ hu hv; rw [MalcevRing.lie_add]; exact W.add_mem hu hv
    · intro r u _ hu; rw [MalcevAlgebra.lie_smul]; exact W.smul_mem r hu

/-- A finite chain of ideals of `M` from `⊥` to `I` with abelian quotients. -/
@[expose] def HasAbelianIdealChain {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (I : MalcevIdeal K M) : Prop :=
  ∃ (r : ℕ) (B : Fin (r + 1) → MalcevIdeal K M),
    (B 0).toSubmodule = ⊥ ∧
    (B (Fin.last r)).toSubmodule = I.toSubmodule ∧
    (∀ i : Fin r, (B i.castSucc).toSubmodule ≤ (B i.succ).toSubmodule) ∧
    (∀ i : Fin r, ∀ x ∈ (B i.succ).toSubmodule, ∀ y ∈ (B i.succ).toSubmodule,
      ⁅x, y⁆ ∈ (B i.castSucc).toSubmodule)

/-- Every nilpotent ideal `I` of a finite-dimensional Malcev algebra `M` in characteristic zero
admits a finite chain of ideals of `M` from `⊥` to `I` with abelian quotients. -/
theorem hasAbelianIdealChain_of_nilpotent_ideal {K : Type*} [Field K] [CharZero K] :
    ∀ (d : ℕ) {M : Type*} [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
      (I : MalcevIdeal K M),
      Module.finrank K I.toSubmodule ≤ d →
      NonAssocAlgebra.IsNilpotent K (MalcevBracketRing I.toSubMalcev.toSubmodule) →
      HasAbelianIdealChain I := by
  intro d
  induction d with
  | zero =>
    intro M _ _ _ I hfin _
    have hbot : I.toSubmodule = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hfin)
    refine ⟨0, fun _ ↦ I, hbot, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro M _ _ _ I hfin hnil
    by_cases hbot : I.toSubmodule = ⊥
    · refine ⟨0, fun _ ↦ I, hbot, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨A, hA_ne, hA_le, hA_ab⟩ :=
        exists_nonzero_abelian_ideal_of_nilpotent_ideal I hbot hnil
      let q := MalcevQuot.mkQLin A
      let Iq : MalcevIdeal K (MalcevQuot A) :=
        { toSubmodule := I.toSubmodule.map q
          lie_mem := by
            intro m x hx
            obtain ⟨m₀, rfl⟩ := MalcevQuot.mkQLin_surjective A m
            obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.mp hx
            rw [MalcevQuot.mkQLin_lie]
            exact Submodule.mem_map_of_mem (I.lie_mem m₀ x₀ hx₀) }
      have hfin_lt : Module.finrank K Iq.toSubmodule < Module.finrank K I.toSubmodule := by
        let qI : I.toSubmodule →ₗ[K] MalcevQuot A := q.comp I.toSubmodule.subtype
        have hrange : LinearMap.range qI = Iq.toSubmodule := by
          ext y; simp [qI, Iq]
        have hker_ne : LinearMap.ker qI ≠ ⊥ := by
          obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne
          intro hk
          have hmem : (⟨a, hA_le ha_mem⟩ : I.toSubmodule) ∈ LinearMap.ker qI := by
            rw [LinearMap.mem_ker]
            exact (MalcevQuot.mkQLin_eq_zero A a).mpr ha_mem
          rw [hk, Submodule.mem_bot] at hmem
          exact ha_ne (congrArg Subtype.val hmem)
        have hpos : 0 < Module.finrank K (LinearMap.ker qI) := by
          obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          exact Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker qI
        rw [hrange] at hrn
        omega
      have hnil_q : NonAssocAlgebra.IsNilpotent K
          (MalcevBracketRing Iq.toSubMalcev.toSubmodule) := by
        obtain ⟨k, hk1, hk0⟩ := hnil
        refine ⟨k, hk1, ?_⟩
        let φ : MalcevBracketRing I.toSubMalcev.toSubmodule →ₗ[K]
            MalcevBracketRing Iq.toSubMalcev.toSubmodule :=
          { toFun := fun x ↦ MalcevBracketRing.of
              ⟨q (MalcevBracketRing.toMalcev x).val,
                Submodule.mem_map_of_mem (MalcevBracketRing.toMalcev x).property⟩
            map_add' := fun x y ↦ by
              apply congrArg MalcevBracketRing.of; apply Subtype.ext; exact map_add q _ _
            map_smul' := fun r x ↦ by
              apply congrArg MalcevBracketRing.of; apply Subtype.ext; exact map_smul q r _ }
        have hφ_mul : ∀ x y : MalcevBracketRing I.toSubMalcev.toSubmodule,
            φ (x * y) = φ x * φ y := fun x y ↦ by
          apply congrArg MalcevBracketRing.of; apply Subtype.ext
          exact (MalcevQuot.mkQLin_lie A _ _).symm
        have hsurj : Function.Surjective φ := by
          intro y
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp (MalcevBracketRing.toMalcev y).property
          refine ⟨MalcevBracketRing.of ⟨x, hx⟩, ?_⟩
          apply congrArg MalcevBracketRing.of
          apply Subtype.ext
          exact hxy
        have hmap : ∀ m : ℕ, 1 ≤ m →
            NonAssocAlgebra.lowerPower K (MalcevBracketRing Iq.toSubMalcev.toSubmodule) m ≤
            (NonAssocAlgebra.lowerPower K (MalcevBracketRing I.toSubMalcev.toSubmodule) m).map φ :=
          by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hm1
            rcases m with _ | m
            · omega
            · rcases m with _ | m
              · rw [NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one]
                intro y _
                obtain ⟨x, rfl⟩ := hsurj y
                exact Submodule.mem_map_of_mem Submodule.mem_top
              · rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega : 2 ≤ m + 2)]
                refine iSup₂_le fun i hi ↦ ?_
                rw [NonAssocAlgebra.mulSubmodule_le_iff]
                simp only [Finset.mem_Ico] at hi
                intro u hu v hv
                have hu' := ihm i (by omega) (by omega) hu
                have hv' := ihm (m + 2 - i) (by omega) (by omega) hv
                obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu'
                obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv'
                rw [← hφ_mul u₀ v₀]
                refine Submodule.mem_map_of_mem ?_
                rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega : 2 ≤ m + 2)]
                refine Submodule.mem_iSup_of_mem i ?_
                refine Submodule.mem_iSup_of_mem (Finset.mem_Ico.mpr hi) ?_
                exact NonAssocAlgebra.mul_mem_mulSubmodule hu₀ hv₀
        refine eq_bot_iff.mpr ((hmap k hk1).trans ?_)
        rw [hk0, Submodule.map_bot]
      obtain ⟨r, C, hC0, hCr, hCle, hCab⟩ := ih Iq (by omega) hnil_q
      let liftIdeal : MalcevIdeal K (MalcevQuot A) → MalcevIdeal K M := fun J ↦
        { toSubmodule := J.toSubmodule.comap q
          lie_mem := fun m x hx ↦ by
            rw [Submodule.mem_comap] at hx ⊢
            change q ⁅m, x⁆ ∈ J.toSubmodule
            rw [← MalcevQuot.mkQLin_lie A m x]
            exact J.lie_mem (q m) (q x) hx }
      let botIdeal : MalcevIdeal K M :=
        { toSubmodule := ⊥
          lie_mem := fun m x hx ↦ by
            rw [(Submodule.mem_bot K).mp hx, MalcevRing.lie_zero]; rfl }
      let B : Fin (r + 2) → MalcevIdeal K M :=
        Fin.cons botIdeal (fun j ↦ liftIdeal (C j))
      refine ⟨r + 1, B, rfl, ?_, ?_, ?_⟩
      · change (C (Fin.last r)).toSubmodule.comap q = I.toSubmodule
        rw [hCr]
        ext x
        simp only [Submodule.mem_comap, Iq, Submodule.mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have h0 : q (x - y) = 0 := by rw [map_sub, hyx, sub_self]
          have hmem : x - y ∈ A.toSubmodule := (MalcevQuot.mkQLin_eq_zero A _).mp h0
          have : x = (x - y) + y := by abel
          rw [this]
          exact I.toSubmodule.add_mem (hA_le hmem) hy
        · intro hx; exact ⟨x, hx, rfl⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact bot_le
        | succ j => exact Submodule.comap_mono (hCle j)
      · intro i x hx y hy
        cases i using Fin.cases with
        | zero =>
          have hx' : x ∈ A.toSubmodule := by
            have : q x ∈ (C 0).toSubmodule := hx
            rw [hC0, Submodule.mem_bot] at this
            exact (MalcevQuot.mkQLin_eq_zero A x).mp this
          have hy' : y ∈ A.toSubmodule := by
            have : q y ∈ (C 0).toSubmodule := hy
            rw [hC0, Submodule.mem_bot] at this
            exact (MalcevQuot.mkQLin_eq_zero A y).mp this
          rw [hA_ab x hx' y hy']
          exact Submodule.zero_mem _
        | succ j =>
          change q ⁅x, y⁆ ∈ (C j.castSucc).toSubmodule
          rw [← MalcevQuot.mkQLin_lie A x y]
          exact hCab j (q x) hx (q y) hy

/-- The submodule `L(I) + D(I, M)` of `Module.End K M` associated to a Malcev ideal `I`. -/
def idealMulSubmodule {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (I : MalcevIdeal K M) : Submodule K (Module.End K M) :=
  I.toSubmodule.map (mulL K M) ⊔
    Submodule.span K {T | ∃ a ∈ I.toSubmodule, ∃ m : M, T = innerD K M a m}

private theorem idealMulSubmodule_le_mulLieAlg {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] (I : MalcevIdeal K M) :
    idealMulSubmodule I ≤ (mulLieAlg K M).toSubmodule := by
  refine sup_le ?_ ?_
  · rintro _ ⟨a, _, rfl⟩; exact mulL_mem_mulLieAlg K M a
  · rw [Submodule.span_le]
    rintro _ ⟨a, _, m, rfl⟩; exact innerD_mem_mulLieAlg K M a m

/-- The Lie ideal `L(I) + D(I, M)` of `mulLieAlg K M` associated to a Malcev ideal `I`. -/
def idealMulLieIdeal {K M : Type*} [Field K] [CharZero K] [MalcevRing M]
    [MalcevAlgebra K M] (I : MalcevIdeal K M) : LieIdeal K (mulLieAlg K M) where
  toSubmodule := (idealMulSubmodule I).comap (mulLieAlg K M).toSubmodule.subtype
  lie_mem := by
    intro T U hU
    change ⁅T.val, U.val⁆ ∈ idealMulSubmodule I
    obtain ⟨b, D, hD, hTeq⟩ := exists_mulL_add_innerDer K M T.property
    have hD_der := isDer_of_mem_innerDerSubmodule K M hD
    have hD_pres : ∀ x ∈ I.toSubmodule, D x ∈ I.toSubmodule := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hD
      · rintro _ ⟨u, v, rfl⟩; exact I.sagleInnerEnd_mem u v hx
      · exact I.toSubmodule.zero_mem
      · intro f g _ _ hf hg; exact I.toSubmodule.add_mem hf hg
      · intro r f _ hf; exact I.toSubmodule.smul_mem r hf
    rw [hTeq, add_lie]
    have hU' : U.val ∈ idealMulSubmodule I := hU
    rw [idealMulSubmodule, Submodule.mem_sup] at hU'
    obtain ⟨U₁, hU₁, U₂, hU₂, hUeq⟩ := hU'
    rw [← hUeq, lie_add, lie_add]
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hU₁
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [lie_mulL_mulL]
      refine sub_mem ?_ ?_
      · rw [innerD_skew K M b a]
        exact neg_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨a, ha, b, rfl⟩))
      · exact Submodule.mem_sup_left ⟨⁅b, a⁆, I.lie_mem b a ha, rfl⟩
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hU₂
      · rintro _ ⟨c, hc, m, rfl⟩
        rw [← lie_skew (mulL K M b) (innerD K M c m),
          lie_isDer_mulL (innerD_isDer K M c m) b]
        exact neg_mem (Submodule.mem_sup_left
          ⟨innerD K M c m b, I.sagleInnerEnd_mem_of_left hc m b, rfl⟩)
      · rw [lie_zero]; exact zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [lie_isDer_mulL hD_der a]
      exact Submodule.mem_sup_left ⟨D a, hD_pres a ha, rfl⟩
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hU₂
      · rintro _ ⟨c, hc, m, rfl⟩
        rw [lie_isDer_innerD hD_der c m]
        exact add_mem
          (Submodule.mem_sup_right (Submodule.subset_span ⟨D c, hD_pres c hc, m, rfl⟩))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨c, hc, D m, rfl⟩))
      · rw [lie_zero]; exact zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu

/-- Inductive solvability step for `idealMulLieIdeal` across an abelian quotient `B / A`. -/
theorem isSolvable_idealMulLieIdeal_step {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] {A B : MalcevIdeal K M}
    (hAB : A.toSubmodule ≤ B.toSubmodule)
    (hbr : ∀ x ∈ B.toSubmodule, ∀ y ∈ B.toSubmodule, ⁅x, y⁆ ∈ A.toSubmodule)
    (hA : LieAlgebra.IsSolvable (idealMulLieIdeal A)) :
    LieAlgebra.IsSolvable (idealMulLieIdeal B) := by
  let IA := idealMulLieIdeal A
  let IB := idealMulLieIdeal B
  have hle : IA ≤ IB := by
    intro T hT
    change T.val ∈ idealMulSubmodule B
    have h1 : idealMulSubmodule A ≤ idealMulSubmodule B :=
      sup_le_sup (Submodule.map_mono hAB)
        (Submodule.span_mono fun _ ⟨a, ha, m, hm⟩ ↦ ⟨a, hAB ha, m, hm⟩)
    exact h1 hT
  let IA_in_IB : LieIdeal K IB :=
    { toSubmodule := IA.toSubmodule.comap IB.toSubmodule.subtype
      lie_mem := fun {x y} hy ↦ IA.lie_mem (x := x.val) hy }
  have hD_bm_b' : ∀ {b : M}, b ∈ B.toSubmodule → ∀ m : M, ∀ {b' : M}, b' ∈ B.toSubmodule →
      innerD K M b m b' ∈ A.toSubmodule := by
    intro b hb m b' hb'
    rw [innerD_apply]
    exact A.toSubmodule.add_mem
      (A.toSubmodule.sub_mem (hbr b hb ⁅m, b'⁆ (B.lie_mem m b' hb'))
        (A.lie_mem m ⁅b, b'⁆ (hbr b hb b' hb')))
      (hbr ⁅b, m⁆ (B.lie_mem_right hb m) b' hb')
  have hD_bb_m : ∀ {b₁ : M}, b₁ ∈ B.toSubmodule → ∀ {b₂ : M}, b₂ ∈ B.toSubmodule → ∀ m : M,
      innerD K M b₁ b₂ m ∈ A.toSubmodule := by
    intro b₁ hb₁ b₂ hb₂ m
    rw [innerD_apply]
    exact A.toSubmodule.add_mem
      (A.toSubmodule.sub_mem (hbr b₁ hb₁ ⁅b₂, m⁆ (B.lie_mem_right hb₂ m))
        (hbr b₂ hb₂ ⁅b₁, m⁆ (B.lie_mem_right hb₁ m)))
      (A.lie_mem_right (hbr b₁ hb₁ b₂ hb₂) m)
  let DBB : Submodule K (Module.End K M) :=
    Submodule.span K {T | ∃ b₁ ∈ B.toSubmodule, ∃ b₂ ∈ B.toSubmodule, T = innerD K M b₁ b₂}
  have hbr1 : ∀ T₁ ∈ idealMulSubmodule B, ∀ T₂ ∈ idealMulSubmodule B,
      ⁅T₁, T₂⁆ ∈ DBB ⊔ idealMulSubmodule A := by
    intro T₁ hT₁ T₂ hT₂
    rw [idealMulSubmodule, Submodule.mem_sup] at hT₁ hT₂
    obtain ⟨U₁, hU₁, V₁, hV₁, rfl⟩ := hT₁
    obtain ⟨U₂, hU₂, V₂, hV₂, rfl⟩ := hT₂
    obtain ⟨b₁, hb₁, rfl⟩ := Submodule.mem_map.mp hU₁
    obtain ⟨b₂, hb₂, rfl⟩ := Submodule.mem_map.mp hU₂
    rw [add_lie, lie_add, lie_add]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [lie_mulL_mulL]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨b₁, hb₁, b₂, hb₂, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨⁅b₁, b₂⁆, hbr b₁ hb₁ b₂ hb₂, rfl⟩))
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hV₂
      · rintro _ ⟨b, hb, m, rfl⟩
        rw [← lie_skew (mulL K M b₁) (innerD K M b m),
          lie_isDer_mulL (innerD_isDer K M b m) b₁]
        exact neg_mem (Submodule.mem_sup_right
          (Submodule.mem_sup_left ⟨innerD K M b m b₁, hD_bm_b' hb m hb₁, rfl⟩))
      · rw [lie_zero]; exact zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hV₁
      · rintro _ ⟨b, hb, m, rfl⟩
        rw [lie_isDer_mulL (innerD_isDer K M b m) b₂]
        exact Submodule.mem_sup_right
          (Submodule.mem_sup_left ⟨innerD K M b m b₂, hD_bm_b' hb m hb₂, rfl⟩)
      · rw [zero_lie]; exact zero_mem _
      · intro u v _ _ hu hv; rw [add_lie]; exact add_mem hu hv
      · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hV₁
      · rintro _ ⟨c₁, hc₁, m₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hV₂
        · rintro _ ⟨c₂, hc₂, m₂, rfl⟩
          rw [lie_isDer_innerD (innerD_isDer K M c₁ m₁) c₂ m₂]
          exact add_mem
            (Submodule.mem_sup_right (Submodule.mem_sup_right
              (Submodule.subset_span ⟨innerD K M c₁ m₁ c₂, hD_bm_b' hc₁ m₁ hc₂, m₂, rfl⟩)))
            (Submodule.mem_sup_left (Submodule.subset_span
              ⟨c₂, hc₂, innerD K M c₁ m₁ m₂, B.sagleInnerEnd_mem_of_left hc₁ m₁ m₂, rfl⟩))
        · rw [lie_zero]; exact zero_mem _
        · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
        · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
      · rw [zero_lie]; exact zero_mem _
      · intro u v _ _ hu hv; rw [add_lie]; exact add_mem hu hv
      · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu
  have hbr2 : ∀ T₁ ∈ DBB, ∀ T₂ ∈ idealMulSubmodule B, ⁅T₁, T₂⁆ ∈ idealMulSubmodule A := by
    intro T₁ hT₁ T₂ hT₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT₁
    · rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rw [idealMulSubmodule, Submodule.mem_sup] at hT₂
      obtain ⟨U₂, hU₂, V₂, hV₂, rfl⟩ := hT₂
      obtain ⟨b₃, hb₃, rfl⟩ := Submodule.mem_map.mp hU₂
      rw [lie_add]
      refine add_mem ?_ ?_
      · rw [lie_isDer_mulL (innerD_isDer K M b₁ b₂) b₃]
        exact Submodule.mem_sup_left ⟨innerD K M b₁ b₂ b₃, hD_bm_b' hb₁ b₂ hb₃, rfl⟩
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ hV₂
        · rintro _ ⟨b₃, hb₃, m, rfl⟩
          rw [lie_isDer_innerD (innerD_isDer K M b₁ b₂) b₃ m]
          refine add_mem ?_ ?_
          · exact Submodule.mem_sup_right
              (Submodule.subset_span ⟨innerD K M b₁ b₂ b₃, hD_bm_b' hb₁ b₂ hb₃, m, rfl⟩)
          · rw [innerD_skew K M b₃]
            exact neg_mem (Submodule.mem_sup_right
              (Submodule.subset_span ⟨innerD K M b₁ b₂ m, hD_bb_m hb₁ hb₂ m, b₃, rfl⟩))
        · rw [lie_zero]; exact zero_mem _
        · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
        · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact add_mem hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu
  have hq_solv : LieAlgebra.IsSolvable (IB ⧸ IA_in_IB) := by
    refine ⟨⟨2, ?_⟩⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero, eq_bot_iff]
    rw [LieSubmodule.lie_le_iff]
    intro X hX Y hY
    let M₁ : LieIdeal ℤ (IB ⧸ IA_in_IB) :=
      { carrier := {Z | ∃ T : IB, IA_in_IB.mkQ T = Z ∧ T.val.val ∈ DBB ⊔ idealMulSubmodule A}
        zero_mem' := ⟨0, map_zero _, zero_mem _⟩
        add_mem' := by
          rintro _ _ ⟨t₁, rfl, ht₁⟩ ⟨t₂, rfl, ht₂⟩
          exact ⟨t₁ + t₂, map_add _ _ _, add_mem ht₁ ht₂⟩
        smul_mem' := by
          rintro n _ ⟨t, rfl, ht⟩
          refine ⟨n • t, map_zsmul _ _ _, ?_⟩
          change n • t.val.val ∈ DBB ⊔ idealMulSubmodule A
          exact zsmul_mem ht n
        lie_mem := by
          rintro u _ ⟨t, rfl, _⟩
          obtain ⟨u₀, rfl⟩ := IA_in_IB.surjective_mkQ u
          exact ⟨⁅u₀, t⁆, rfl, hbr1 u₀.val.val u₀.property t.val.val t.property⟩ }
    have hD1_le : ⁅(⊤ : LieIdeal ℤ (IB ⧸ IA_in_IB)), (⊤ : LieIdeal ℤ (IB ⧸ IA_in_IB))⁆ ≤ M₁ := by
      rw [LieSubmodule.lie_le_iff]
      intro u _ v _
      obtain ⟨u₀, rfl⟩ := IA_in_IB.surjective_mkQ u
      obtain ⟨v₀, rfl⟩ := IA_in_IB.surjective_mkQ v
      exact ⟨⁅u₀, v₀⁆, rfl, hbr1 u₀.val.val u₀.property v₀.val.val v₀.property⟩
    obtain ⟨T₁, rfl, hT₁⟩ := hD1_le hX
    obtain ⟨T₂, rfl, hT₂⟩ := hD1_le hY
    rw [LieSubmodule.mem_bot, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    change ⁅T₁.val.val, T₂.val.val⁆ ∈ idealMulSubmodule A
    rw [Submodule.mem_sup] at hT₁
    obtain ⟨D₁, hD₁, A₁, hA₁, h1eq⟩ := hT₁
    rw [← h1eq, add_lie]
    refine add_mem (hbr2 D₁ hD₁ T₂.val.val T₂.property) ?_
    have hA₁_mem : (⟨A₁, idealMulSubmodule_le_mulLieAlg A hA₁⟩ : mulLieAlg K M) ∈ IA := hA₁
    have hlie : ⁅T₂.val.val, A₁⁆ ∈ idealMulSubmodule A := IA.lie_mem (x := T₂.val) hA₁_mem
    rw [← lie_skew A₁ T₂.val.val]
    exact neg_mem hlie
  have hIA_solv : LieAlgebra.IsSolvable IA_in_IB := by
    let e : IA_in_IB ≃ₗ⁅K⁆ IA :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    exact (LieAlgebra.solvable_iff_equiv_solvable e (R := K)).mpr hA
  exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient IA_in_IB hIA_solv hq_solv

/-- If a Malcev ideal `I` admits a finite chain of ideals of `M` with abelian quotients, then the
associated Lie ideal `idealMulLieIdeal I ≤ mulLieAlg K M` is solvable. -/
theorem isSolvable_idealMulLieIdeal_of_chain {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] {I : MalcevIdeal K M}
    (hchain : HasAbelianIdealChain I) :
    LieAlgebra.IsSolvable (idealMulLieIdeal I) := by
  obtain ⟨r, B, hB0, hBr, hBle, hBbr⟩ := hchain
  have hstep : ∀ k (hk : k ≤ r), LieAlgebra.IsSolvable (idealMulLieIdeal (B ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hzero : ∀ z : idealMulLieIdeal (B 0), z.val.val = 0 := by
        intro z
        have hz : z.val.val ∈ idealMulSubmodule (B 0) := z.property
        rw [idealMulSubmodule, hB0, Submodule.map_bot, bot_sup_eq] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, ha, m, rfl⟩
          rw [(Submodule.mem_bot K).mp ha]
          ext v; simp [innerD_apply]
        · rfl
        · intro u v _ _ hu hv; rw [hu, hv, add_zero]
        · intro c u _ hu; rw [hu, smul_zero]
      refine ⟨⟨0, ?_⟩⟩
      rw [eq_bot_iff]
      intro z _
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext (Subtype.ext (hzero z))
    | succ k ih =>
      intro hk
      exact isSolvable_idealMulLieIdeal_step (hBle ⟨k, by omega⟩) (hBbr ⟨k, by omega⟩)
        (ih (by omega))
  have hEq : idealMulLieIdeal (B (Fin.last r)) = idealMulLieIdeal I := by
    ext T
    change T.val ∈ idealMulSubmodule (B (Fin.last r)) ↔ T.val ∈ idealMulSubmodule I
    simp only [idealMulSubmodule, hBr]
  have hlast := hstep r le_rfl
  rwa [show (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r from rfl, hEq] at hlast

/-- If the top ideal of `M` admits an abelian ideal chain, then `mulLieAlg K M` is solvable. -/
theorem isSolvable_mulLieAlg_of_chain {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] {I : MalcevIdeal K M}
    (hItop : I.toSubmodule = ⊤) (hchain : HasAbelianIdealChain I) :
    LieAlgebra.IsSolvable (mulLieAlg K M) := by
  have hsolv := isSolvable_idealMulLieIdeal_of_chain hchain
  have htop : idealMulLieIdeal I = ⊤ := by
    rw [eq_top_iff]
    intro T _
    change T.val ∈ idealMulSubmodule I
    obtain ⟨a, D, hD, hTeq⟩ := exists_mulL_add_innerDer K M T.property
    rw [hTeq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_sup_left ⟨a, hItop ▸ Submodule.mem_top, rfl⟩
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hD
      · rintro _ ⟨u, v, rfl⟩
        exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨u, hItop ▸ Submodule.mem_top, v, rfl⟩)
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; exact Submodule.smul_mem _ r hu
  let e : idealMulLieIdeal I ≃ₗ⁅K⁆ mulLieAlg K M :=
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x, htop ▸ LieSubmodule.mem_top x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  exact (LieAlgebra.solvable_iff_equiv_solvable e (R := K)).mp hsolv

end AbelianIdealAndChains

end PaperLib.MalcevAlgebra
