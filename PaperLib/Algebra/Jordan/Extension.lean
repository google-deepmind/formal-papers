module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Ideal
public import Mathlib.Algebra.Jordan.Basic

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Direct Products and Extensions of Commutative Jordan Algebras

Over an arbitrary commutative ring `R`, this module develops direct products and extensions of
commutative non-associative and Jordan `R`-algebras:

1. **Direct product algebras**: `CommJordan.ProdAlg L M` ($L \oplus M$) with componentwise
   operations, `IsCommJordan` inheritance, canonical inclusions `inl`, `inr`, projections `fstHom`,
   `sndHom`, and swap isomorphism `comm`.
2. **Extensions and equivalence**: `CommJordan.IsExtension`, `CommJordan.isExtension_iff_exact`,
   `CommJordan.IsEquivExtension` (equivalence relation lemmas), `CommJordan.IsTrivialExtension`,
   `CommJordan.IsSplitExtension`, `CommJordan.IsCentralExtension`, triviality of the kernel
   multiplication in any central extension (`IsCentralExtension.mul_eq_zero`), first isomorphism
   theorem `quotientKerEquivOfSurjective`, and equivalence between trivial extensions and
   `ProdAlg L M` (`isTrivialExtension_iff_isEquivExtension_prodAlg`).

## Main declarations

- `CommJordan.ProdAlg`, `CommJordan.ProdAlg.inl`, `CommJordan.ProdAlg.inr`,
  `CommJordan.ProdAlg.fstHom`, `CommJordan.ProdAlg.sndHom`, `CommJordan.ProdAlg.comm`,
  `CommJordan.ProdAlg.toProdLinearEquiv`
- `CommJordan.IsExtension`, `CommJordan.isExtension_iff_exact`,
  `CommJordan.isExtension_prodAlg_inl_sndHom`, `CommJordan.isExtension_prodAlg_inr_fstHom`
- `CommJordan.IsEquivExtension`, `CommJordan.isEquivExtension_refl`,
  `CommJordan.isEquivExtension_symm`, `CommJordan.isEquivExtension_trans`
- `CommJordan.IsTrivialExtension`, `CommJordan.IsSplitExtension`,
  `CommJordan.IsCentralExtension`, `CommJordan.IsTrivialExtension.isSplitExtension`,
  `CommJordan.IsCentralExtension.mul_eq_zero`, `CommJordan.quotientKerEquivOfSurjective`,
  `CommJordan.isTrivialExtension_iff_isEquivExtension_prodAlg`

## References

* A. S. Hegazi, H. Abdelwahab, *Construction of Nilpotent Jordan Algebras Over any Arbitrary
  Fields*, arXiv:1301.6349 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

/-! ### 1. Direct Product of Commutative Jordan Algebras -/

/-- Direct product algebra `L ⊕ M` of two non-unital non-associative `R`-algebras with
componentwise operations. -/
@[ext]
structure ProdAlg (L M : Type*) where
  /-- First component in `L`. -/
  fst : L
  /-- Second component in `M`. -/
  snd : M

namespace ProdAlg

section Operations

variable {L M : Type*}

/-- Zero element `⟨0, 0⟩` of `ProdAlg L M`. -/
instance [Zero L] [Zero M] : Zero (ProdAlg L M) := ⟨⟨0, 0⟩⟩

/-- Default inhabited element `0` of `ProdAlg L M`. -/
instance [Zero L] [Zero M] : Inhabited (ProdAlg L M) := ⟨0⟩

/-- Componentwise addition on `ProdAlg L M`. -/
instance [Add L] [Add M] : Add (ProdAlg L M) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `ProdAlg L M`. -/
instance [Neg L] [Neg M] : Neg (ProdAlg L M) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `ProdAlg L M`. -/
instance [Sub L] [Sub M] : Sub (ProdAlg L M) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Componentwise multiplication on `ProdAlg L M`. -/
instance [Mul L] [Mul M] : Mul (ProdAlg L M) := ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.snd⟩⟩

/-- Componentwise scalar multiplication on `ProdAlg L M`. -/
instance {S : Type*} [SMul S L] [SMul S M] : SMul S (ProdAlg L M) :=
  ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

@[simp, grind =] theorem zero_fst [Zero L] [Zero M] : (0 : ProdAlg L M).fst = 0 := rfl

@[simp, grind =] theorem zero_snd [Zero L] [Zero M] : (0 : ProdAlg L M).snd = 0 := rfl

@[simp, grind =] theorem add_fst [Add L] [Add M] (x y : ProdAlg L M) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd [Add L] [Add M] (x y : ProdAlg L M) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst [Neg L] [Neg M] (x : ProdAlg L M) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd [Neg L] [Neg M] (x : ProdAlg L M) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst [Sub L] [Sub M] (x y : ProdAlg L M) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd [Sub L] [Sub M] (x y : ProdAlg L M) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem mul_fst [Mul L] [Mul M] (x y : ProdAlg L M) :
    (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem mul_snd [Mul L] [Mul M] (x y : ProdAlg L M) :
    (x * y).snd = x.snd * y.snd := rfl

@[simp, grind =] theorem smul_fst {S : Type*} [SMul S L] [SMul S M] (s : S) (x : ProdAlg L M) :
    (s • x).fst = s • x.fst := rfl

@[simp, grind =] theorem smul_snd {S : Type*} [SMul S L] [SMul S M] (s : S) (x : ProdAlg L M) :
    (s • x).snd = s • x.snd := rfl

section Rings

variable [NonUnitalNonAssocCommRing L] [NonUnitalNonAssocCommRing M]

/-- Non-unital nonassociative commutative ring structure on `ProdAlg L M`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (ProdAlg L M) where
  add_assoc _ _ _ := ProdAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ProdAlg.ext (zero_add _) (zero_add _)
  add_zero _ := ProdAlg.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := ProdAlg.ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ n x := ProdAlg.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul := (· • ·)
  zsmul_zero' x := ProdAlg.ext (SubNegMonoid.zsmul_zero' x.fst) (SubNegMonoid.zsmul_zero' x.snd)
  zsmul_succ' n x :=
    ProdAlg.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x :=
    ProdAlg.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel _ := ProdAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ProdAlg.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ProdAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib _ _ _ := ProdAlg.ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib _ _ _ := ProdAlg.ext (right_distrib _ _ _) (right_distrib _ _ _)
  zero_mul _ := ProdAlg.ext (zero_mul _) (zero_mul _)
  mul_zero _ := ProdAlg.ext (mul_zero _) (mul_zero _)
  mul_comm _ _ := ProdAlg.ext (mul_comm _ _) (mul_comm _ _)

/-- Direct product of commutative Jordan algebras is a commutative Jordan algebra. -/
instance instIsCommJordan [IsCommJordan L] [IsCommJordan M] : IsCommJordan (ProdAlg L M) where
  lmul_comm_rmul_rmul x y := ProdAlg.ext
    (IsCommJordan.lmul_comm_rmul_rmul x.fst y.fst)
    (IsCommJordan.lmul_comm_rmul_rmul x.snd y.snd)

variable {R : Type*} [CommRing R] [Module R L] [Module R M]

/-- `R`-module structure on `ProdAlg L M`. -/
instance instModule : Module R (ProdAlg L M) where
  one_smul _ := ProdAlg.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ProdAlg.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ProdAlg.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ProdAlg.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ProdAlg.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ProdAlg.ext (zero_smul R _) (zero_smul R _)

/-- Left scalar associativity on `ProdAlg L M`. -/
instance instIsScalarTower [IsScalarTower R L L] [IsScalarTower R M M] :
    IsScalarTower R (ProdAlg L M) (ProdAlg L M) where
  smul_assoc r x y := ProdAlg.ext (smul_assoc r x.fst y.fst) (smul_assoc r x.snd y.snd)

/-- Right scalar commutativity on `ProdAlg L M`. -/
instance instSMulCommClass [SMulCommClass R L L] [SMulCommClass R M M] :
    SMulCommClass R (ProdAlg L M) (ProdAlg L M) where
  smul_comm r x y := ProdAlg.ext (smul_comm r x.fst y.fst) (smul_comm r x.snd y.snd)

end Rings

section Maps

variable (R L M : Type*) [CommRing R]
  [NonUnitalNonAssocCommRing L] [Module R L]
  [NonUnitalNonAssocCommRing M] [Module R M]

/-- Canonical `R`-algebra inclusion `L →ₙₐ[R] ProdAlg L M` given by `l ↦ (l, 0)`. -/
def inl : L →ₙₐ[R] ProdAlg L M where
  toFun l := ⟨l, 0⟩
  map_mul' _ _ := ProdAlg.ext rfl (mul_zero 0).symm
  map_zero' := rfl
  map_add' _ _ := ProdAlg.ext rfl (add_zero 0).symm
  map_smul' _ _ := ProdAlg.ext rfl (smul_zero _).symm

/-- Canonical `R`-algebra inclusion `M →ₙₐ[R] ProdAlg L M` given by `m ↦ (0, m)`. -/
def inr : M →ₙₐ[R] ProdAlg L M where
  toFun m := ⟨0, m⟩
  map_mul' _ _ := ProdAlg.ext (mul_zero 0).symm rfl
  map_zero' := rfl
  map_add' _ _ := ProdAlg.ext (add_zero 0).symm rfl
  map_smul' _ _ := ProdAlg.ext (smul_zero _).symm rfl

/-- First coordinate projection `ProdAlg L M →ₙₐ[R] L`. -/
def fstHom : ProdAlg L M →ₙₐ[R] L where
  toFun := fst
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Second coordinate projection `ProdAlg L M →ₙₐ[R] M`. -/
def sndHom : ProdAlg L M →ₙₐ[R] M where
  toFun := snd
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Commutativity isomorphism `ProdAlg L M ≃ₙₐ[R] ProdAlg M L`. -/
def comm : ProdAlg L M ≃ₙₐ[R] ProdAlg M L where
  toFun x := ⟨x.snd, x.fst⟩
  invFun x := ⟨x.snd, x.fst⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear equivalence `ProdAlg L M ≃ₗ[R] L × M`. -/
def toProdLinearEquiv : ProdAlg L M ≃ₗ[R] L × M where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R L M}

@[simp, grind =] theorem inl_apply (l : L) : inl R L M l = ⟨l, 0⟩ := rfl

@[simp, grind =] theorem inr_apply (m : M) : inr R L M m = ⟨0, m⟩ := rfl

@[simp, grind =] theorem fstHom_apply (x : ProdAlg L M) : fstHom R L M x = x.fst := rfl

@[simp, grind =] theorem sndHom_apply (x : ProdAlg L M) : sndHom R L M x = x.snd := rfl

@[simp, grind =] theorem comm_apply (x : ProdAlg L M) : comm R L M x = ⟨x.snd, x.fst⟩ := rfl

@[simp, grind =] theorem comm_symm_apply (x : ProdAlg M L) :
    (comm R L M).symm x = ⟨x.snd, x.fst⟩ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : ProdAlg L M) :
    toProdLinearEquiv R L M x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : L × M) :
    (toProdLinearEquiv R L M).symm p = ⟨p.1, p.2⟩ := rfl

theorem inl_injective : Function.Injective (inl R L M) :=
  fun _ _ h ↦ congrArg fst h

theorem inr_injective : Function.Injective (inr R L M) :=
  fun _ _ h ↦ congrArg snd h

theorem fstHom_surjective : Function.Surjective (fstHom R L M) :=
  fun l ↦ ⟨⟨l, 0⟩, rfl⟩

theorem sndHom_surjective : Function.Surjective (sndHom R L M) :=
  fun m ↦ ⟨⟨0, m⟩, rfl⟩

end Maps

end Operations

end ProdAlg

/-! ### 2. Extensions, Equivalence of Extensions, and Centrality -/

section Extensions

variable {R L J M : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing L] [Module R L]
  [NonUnitalNonAssocCommRing J] [Module R J]
  [NonUnitalNonAssocCommRing M] [Module R M]

/-- A pair `(ε, proj)` of non-unital `R`-algebra homomorphisms `L →ₙₐ[R] J →ₙₐ[R] M` forms an
*extension* of `M` by `L` if `ε` is injective, `proj` is surjective, and `Set.range ε` coincides
with `ker proj`. -/
def IsExtension (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) : Prop :=
  Function.Injective ε ∧ Function.Surjective proj ∧ ∀ x : J, (∃ l : L, ε l = x) ↔ proj x = 0

/-- Definitional unfolding of `CommJordan.IsExtension`. -/
theorem isExtension_def (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) :
    IsExtension ε proj =
      (Function.Injective ε ∧ Function.Surjective proj ∧
        ∀ x : J, (∃ l : L, ε l = x) ↔ proj x = 0) :=
  rfl

/-- Characterization of `CommJordan.IsExtension`. -/
@[simp, grind =]
theorem isExtension_iff {ε : L →ₙₐ[R] J} {proj : J →ₙₐ[R] M} :
    IsExtension ε proj ↔
      Function.Injective ε ∧ Function.Surjective proj ∧ ∀ x : J, (∃ l : L, ε l = x) ↔ proj x = 0 :=
  Iff.rfl

/-- Equivalence between `CommJordan.IsExtension ε proj` and exactness of
`0 → L →ε J →proj M → 0`. -/
theorem isExtension_iff_exact {ε : L →ₙₐ[R] J} {proj : J →ₙₐ[R] M} :
    IsExtension ε proj ↔
      Function.Injective ε ∧ Function.Surjective proj ∧
        Set.range ε = (NonAssocAlgebra.Ideal.ker proj : Set J) := by
  refine ⟨fun ⟨hi, hs, hex⟩ ↦ ⟨hi, hs, ?_⟩, fun ⟨hi, hs, hker⟩ ↦ ⟨hi, hs, ?_⟩⟩
  · ext x; exact (hex x).trans (NonAssocAlgebra.Ideal.mem_ker (f := proj)).symm
  · intro x; exact (Set.ext_iff.mp hker x).trans NonAssocAlgebra.Ideal.mem_ker

/-- `ProdAlg.inl` and `ProdAlg.sndHom` form an extension of `M` by `L`. -/
theorem isExtension_prodAlg_inl_sndHom :
    IsExtension (ProdAlg.inl R L M) (ProdAlg.sndHom R L M) := by
  refine ⟨ProdAlg.inl_injective, ProdAlg.sndHom_surjective, fun x ↦ ?_⟩
  constructor
  · rintro ⟨l, rfl⟩; rfl
  · intro hx; exact ⟨x.fst, ProdAlg.ext rfl hx.symm⟩

/-- `ProdAlg.inr` and `ProdAlg.fstHom` form an extension of `L` by `M`. -/
theorem isExtension_prodAlg_inr_fstHom :
    IsExtension (ProdAlg.inr R L M) (ProdAlg.fstHom R L M) := by
  refine ⟨ProdAlg.inr_injective, ProdAlg.fstHom_surjective, fun x ↦ ?_⟩
  constructor
  · rintro ⟨m, rfl⟩; rfl
  · intro hx; exact ⟨x.snd, ProdAlg.ext hx.symm rfl⟩

/-- Two extensions `L →ε₁ J₁ →p₁ M` and `L →ε₂ J₂ →p₂ M` of `M` by `L` are *equivalent* if there
exists an algebra isomorphism `φ : J₁ ≃ₙₐ[R] J₂` making both triangles commute. -/
def IsEquivExtension {J₁ J₂ : Type*} [NonUnitalNonAssocCommRing J₁] [Module R J₁]
    [NonUnitalNonAssocCommRing J₂] [Module R J₂]
    (ε₁ : L →ₙₐ[R] J₁) (p₁ : J₁ →ₙₐ[R] M)
    (ε₂ : L →ₙₐ[R] J₂) (p₂ : J₂ →ₙₐ[R] M) : Prop :=
  ∃ φ : J₁ ≃ₙₐ[R] J₂, (∀ l : L, φ (ε₁ l) = ε₂ l) ∧ (∀ x : J₁, p₂ (φ x) = p₁ x)

/-- Definitional unfolding of `CommJordan.IsEquivExtension`. -/
theorem isEquivExtension_def {J₁ J₂ : Type*} [NonUnitalNonAssocCommRing J₁] [Module R J₁]
    [NonUnitalNonAssocCommRing J₂] [Module R J₂]
    (ε₁ : L →ₙₐ[R] J₁) (p₁ : J₁ →ₙₐ[R] M)
    (ε₂ : L →ₙₐ[R] J₂) (p₂ : J₂ →ₙₐ[R] M) :
    IsEquivExtension ε₁ p₁ ε₂ p₂ =
      (∃ φ : J₁ ≃ₙₐ[R] J₂, (∀ l : L, φ (ε₁ l) = ε₂ l) ∧ (∀ x : J₁, p₂ (φ x) = p₁ x)) :=
  rfl

/-- Reflexivity of `CommJordan.IsEquivExtension`. -/
theorem isEquivExtension_refl (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) :
    IsEquivExtension ε proj ε proj :=
  ⟨NonUnitalAlgEquiv.refl R J, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of `CommJordan.IsEquivExtension`. -/
theorem isEquivExtension_symm {J₁ J₂ : Type*} [NonUnitalNonAssocCommRing J₁] [Module R J₁]
    [NonUnitalNonAssocCommRing J₂] [Module R J₂]
    {ε₁ : L →ₙₐ[R] J₁} {p₁ : J₁ →ₙₐ[R] M} {ε₂ : L →ₙₐ[R] J₂} {p₂ : J₂ →ₙₐ[R] M}
    (h : IsEquivExtension ε₁ p₁ ε₂ p₂) :
    IsEquivExtension ε₂ p₂ ε₁ p₁ := by
  rcases h with ⟨φ, hε, hp⟩
  refine ⟨φ.symm, fun l ↦ ?_, fun y ↦ ?_⟩
  · rw [← hε l, φ.symm_apply_apply]
  · rw [← hp (φ.symm y), φ.apply_symm_apply]

/-- Transitivity of `CommJordan.IsEquivExtension`. -/
theorem isEquivExtension_trans {J₁ J₂ J₃ : Type*} [NonUnitalNonAssocCommRing J₁] [Module R J₁]
    [NonUnitalNonAssocCommRing J₂] [Module R J₂] [NonUnitalNonAssocCommRing J₃] [Module R J₃]
    {ε₁ : L →ₙₐ[R] J₁} {p₁ : J₁ →ₙₐ[R] M}
    {ε₂ : L →ₙₐ[R] J₂} {p₂ : J₂ →ₙₐ[R] M}
    {ε₃ : L →ₙₐ[R] J₃} {p₃ : J₃ →ₙₐ[R] M}
    (h₁₂ : IsEquivExtension ε₁ p₁ ε₂ p₂) (h₂₃ : IsEquivExtension ε₂ p₂ ε₃ p₃) :
    IsEquivExtension ε₁ p₁ ε₃ p₃ := by
  rcases h₁₂ with ⟨φ, hε₁, hp₁⟩
  rcases h₂₃ with ⟨ψ, hε₂, hp₂⟩
  exact ⟨φ.trans ψ, fun l ↦ by simp [hε₁ l, hε₂ l], fun x ↦ by simp [hp₂, hp₁]⟩

/-- An extension `L →ε J →proj M` is *trivial* if `ker proj` admits a complementary two-sided
ideal in `J`. -/
def IsTrivialExtension (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) : Prop :=
  IsExtension ε proj ∧
    ∃ I : NonAssocAlgebra.Ideal R J,
      IsCompl (NonAssocAlgebra.Ideal.ker proj).toSubmodule I.toSubmodule

/-- Definitional unfolding of `CommJordan.IsTrivialExtension`. -/
theorem isTrivialExtension_def (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) :
    IsTrivialExtension ε proj =
      (IsExtension ε proj ∧
        ∃ I : NonAssocAlgebra.Ideal R J,
          IsCompl (NonAssocAlgebra.Ideal.ker proj).toSubmodule I.toSubmodule) :=
  rfl

/-- An extension `L →ε J →proj M` is *split* if `ker proj` admits a complementary non-unital
`R`-subalgebra in `J`. -/
def IsSplitExtension (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) : Prop :=
  IsExtension ε proj ∧
    ∃ S : NonUnitalSubalgebra R J,
      IsCompl (NonAssocAlgebra.Ideal.ker proj).toSubmodule S.toSubmodule

/-- Definitional unfolding of `CommJordan.IsSplitExtension`. -/
theorem isSplitExtension_def (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) :
    IsSplitExtension ε proj =
      (IsExtension ε proj ∧
        ∃ S : NonUnitalSubalgebra R J,
          IsCompl (NonAssocAlgebra.Ideal.ker proj).toSubmodule S.toSubmodule) :=
  rfl

/-- Every trivial extension is a split extension. -/
theorem IsTrivialExtension.isSplitExtension {ε : L →ₙₐ[R] J} {proj : J →ₙₐ[R] M}
    (h : IsTrivialExtension ε proj) : IsSplitExtension ε proj := by
  rcases h with ⟨hext, I, hI⟩
  exact ⟨hext, I.toNonUnitalSubalgebra, hI⟩

section Central

variable [IsScalarTower R J J] [SMulCommClass R J J]

/-- An extension `L →ε J →proj M` is *central* if `ker proj` is contained in the annihilator
(center) `NonAssocAlgebra.annihilator R J`. -/
def IsCentralExtension (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) : Prop :=
  IsExtension ε proj ∧
    (NonAssocAlgebra.Ideal.ker proj).toSubmodule ≤ NonAssocAlgebra.annihilator R J

/-- Definitional unfolding of `CommJordan.IsCentralExtension`. -/
theorem isCentralExtension_def (ε : L →ₙₐ[R] J) (proj : J →ₙₐ[R] M) :
    IsCentralExtension ε proj =
      (IsExtension ε proj ∧
        (NonAssocAlgebra.Ideal.ker proj).toSubmodule ≤ NonAssocAlgebra.annihilator R J) :=
  rfl

/-- In any central extension `L →ε J →proj M` (with `SMulCommClass R J J` and
`IsScalarTower R J J`), the kernel `L` has trivial multiplication `x * y = 0`. -/
theorem IsCentralExtension.mul_eq_zero
    {ε : L →ₙₐ[R] J} {proj : J →ₙₐ[R] M} (h : IsCentralExtension ε proj) (x y : L) :
    x * y = 0 := by
  have hmem : ε x ∈ NonAssocAlgebra.annihilator R J := by
    apply h.2
    rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker]
    exact (h.1.2.2 (ε x)).mp ⟨x, rfl⟩
  have hmul : ε x * ε y = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hmem (ε y)).1
  apply h.1.1
  rw [map_mul, map_zero, hmul]

end Central

/-- The first isomorphism theorem for an extension: `J ⧸ ker proj ≃ₙₐ[R] M` when `proj` is
surjective. -/
noncomputable def quotientKerEquivOfSurjective (proj : J →ₙₐ[R] M)
    (hsurj : Function.Surjective proj) :
    (J ⧸ NonAssocAlgebra.Ideal.ker proj) ≃ₙₐ[R] M :=
  let φ : (J ⧸ NonAssocAlgebra.Ideal.ker proj) →ₙₐ[R] M :=
    (NonAssocAlgebra.Ideal.ker proj).liftQ proj le_rfl
  let e : (J ⧸ NonAssocAlgebra.Ideal.ker proj) ≃ M :=
    Equiv.ofBijective φ
      ⟨fun x y hxy ↦ by
          obtain ⟨a, rfl⟩ := (NonAssocAlgebra.Ideal.ker proj).mkQ_surjective x
          obtain ⟨b, rfl⟩ := (NonAssocAlgebra.Ideal.ker proj).mkQ_surjective y
          have hsub : proj (a - b) = 0 := by
            rw [map_sub, ← NonAssocAlgebra.Ideal.liftQ_mkQ _ proj le_rfl a,
              ← NonAssocAlgebra.Ideal.liftQ_mkQ _ proj le_rfl b]
            exact sub_eq_zero.mpr hxy
          have hker : a - b ∈ NonAssocAlgebra.Ideal.ker proj :=
            NonAssocAlgebra.Ideal.mem_ker.mpr hsub
          rw [← sub_eq_zero, ← map_sub, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff]
          exact hker,
        fun m ↦ by
          obtain ⟨a, rfl⟩ := hsurj m
          exact ⟨(NonAssocAlgebra.Ideal.ker proj).mkQ a,
            NonAssocAlgebra.Ideal.liftQ_mkQ _ proj le_rfl a⟩⟩
  { e with
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ }

@[simp, grind =]
theorem quotientKerEquivOfSurjective_mkQ (proj : J →ₙₐ[R] M)
    (hsurj : Function.Surjective proj) (x : J) :
    quotientKerEquivOfSurjective proj hsurj ((NonAssocAlgebra.Ideal.ker proj).mkQ x) = proj x :=
  rfl

/-- An extension `L →ε J →proj M` is trivial if and only if it is equivalent to the direct
product extension `L →inl ProdAlg L M →sndHom M`. -/
theorem isTrivialExtension_iff_isEquivExtension_prodAlg
    {ε : L →ₙₐ[R] J} {proj : J →ₙₐ[R] M} :
    IsTrivialExtension ε proj ↔
      IsEquivExtension ε proj (ProdAlg.inl R L M) (ProdAlg.sndHom R L M) := by
  classical
  constructor
  · rintro ⟨hext, I, hI⟩
    let K := NonAssocAlgebra.Ideal.ker proj
    let qEquiv : (J ⧸ K) ≃ₙₐ[R] I := NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hI.symm
    let mEquiv : (J ⧸ K) ≃ₙₐ[R] M := quotientKerEquivOfSurjective proj hext.2.1
    let toM : I ≃ₙₐ[R] M := qEquiv.symm.trans mEquiv
    have htoM : ∀ y : I, toM y = proj (y : J) := fun y ↦ by
      dsimp only [toM, NonUnitalAlgEquiv.trans_apply, qEquiv, mEquiv, K]
      rw [NonAssocAlgebra.Ideal.quotientEquivOfIsCompl_symm_apply,
        quotientKerEquivOfSurjective_mkQ]
    have hexL : ∀ x : K, ∃! l : L, ε l = (x : J) := fun x ↦ by
      have hx : (x : J) ∈ K := x.property
      rw [NonAssocAlgebra.Ideal.mem_ker] at hx
      obtain ⟨l, hl⟩ := (hext.2.2 x.val).mpr hx
      exact ⟨l, hl, fun l' hl' ↦ hext.1 (hl'.trans hl.symm)⟩
    let invK : K → L := fun x ↦ Classical.choose (hexL x)
    have hinvK_spec : ∀ x : K, ε (invK x) = (x : J) := fun x ↦
      (Classical.choose_spec (hexL x)).1
    have hinvK_unique : ∀ (x : K) (l : L), ε l = (x : J) → invK x = l := fun x l hl ↦
      hext.1 ((hinvK_spec x).trans hl.symm)
    let splitEquiv := Submodule.prodEquivOfIsCompl K.toSubmodule I.toSubmodule hI
    let projK : J →ₗ[R] K.toSubmodule :=
      LinearMap.fst R K.toSubmodule I.toSubmodule ∘ₗ splitEquiv.symm.toLinearMap
    let projI : J →ₗ[R] I.toSubmodule :=
      LinearMap.snd R K.toSubmodule I.toSubmodule ∘ₗ splitEquiv.symm.toLinearMap
    have hsplit_eq : ∀ x : J, (projK x : J) + (projI x : J) = x := fun x ↦ by
      simpa [projK, projI, splitEquiv] using splitEquiv.apply_symm_apply x
    have hmul_zero_KI : ∀ (k : K) (i : I), (k : J) * (i : J) = 0 := fun k i ↦
      NonAssocAlgebra.Ideal.mul_eq_zero_of_isCompl hI k.property i.property
    have hmul_zero_IK : ∀ (i : I) (k : K), (i : J) * (k : J) = 0 := fun i k ↦
      NonAssocAlgebra.Ideal.mul_eq_zero_of_isCompl hI.symm i.property k.property
    have hprojK_mul : ∀ x y : J, (projK (x * y) : J) = (projK x : J) * (projK y : J) := by
      intro x y
      let pkx : K := ⟨projK x, (projK x).property⟩
      let pky : K := ⟨projK y, (projK y).property⟩
      let pkxy : K := ⟨projK (x * y), (projK (x * y)).property⟩
      let pix : I := ⟨projI x, (projI x).property⟩
      let piy : I := ⟨projI y, (projI y).property⟩
      let pixy : I := ⟨projI (x * y), (projI (x * y)).property⟩
      have hdecomp : x * y = ((pkx * pky : K) : J) + ((pix * piy : I) : J) := by
        conv_lhs => rw [← hsplit_eq x, ← hsplit_eq y]
        rw [add_mul, mul_add, mul_add, hmul_zero_KI pkx piy, hmul_zero_IK pix pky,
          add_zero, zero_add]
        rfl
      have hxy := hsplit_eq (x * y)
      have hsum : ((pkxy - pkx * pky : K) : J) + ((pixy - pix * piy : I) : J) = 0 := by
        have h0 := sub_eq_zero.mpr (hxy.trans hdecomp)
        rw [← h0]
        simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, pkxy, pkx, pky, pixy, pix, piy]
        abel
      have hK : ((pkxy - pkx * pky : K) : J) ∈ K.toSubmodule ⊓ I.toSubmodule := by
        refine ⟨(pkxy - pkx * pky).property, ?_⟩
        have heq : ((pkxy - pkx * pky : K) : J) = -((pixy - pix * piy : I) : J) :=
          eq_neg_of_add_eq_zero_left hsum
        rw [heq]
        exact I.toSubmodule.neg_mem (pixy - pix * piy).property
      rw [hI.inf_eq_bot, Submodule.mem_bot] at hK
      exact sub_eq_zero.mp hK
    let toK : J → K := fun x ↦ ⟨projK x, (projK x).property⟩
    let φ : J ≃ₙₐ[R] ProdAlg L M :=
      { toFun := fun x ↦ ⟨invK (toK x), proj x⟩
        invFun := fun p ↦ ε p.fst + (toM.symm p.snd : J)
        left_inv := fun x ↦ by
          dsimp only
          have h1 : ε (invK (toK x)) = (projK x : J) := hinvK_spec (toK x)
          have hproj : proj x = proj ((projI x : I.toSubmodule) : J) := by
            conv_lhs => rw [← hsplit_eq x]
            rw [map_add, NonAssocAlgebra.Ideal.mem_ker.mp (projK x).property, zero_add]
          have h2 : ((toM.symm (proj x) : I) : J) = (projI x : J) := by
            have hIeq : toM ⟨projI x, (projI x).property⟩ = proj x := (htoM _).trans hproj.symm
            have hsymm := congrArg toM.symm hIeq
            rw [toM.symm_apply_apply] at hsymm
            exact congrArg Subtype.val hsymm.symm
          rw [h1, h2, hsplit_eq x]
        right_inv := fun p ↦ by
          dsimp only
          have hεK : ε p.fst ∈ K := by
            rw [NonAssocAlgebra.Ideal.mem_ker]
            exact (hext.2.2 (ε p.fst)).mp ⟨p.fst, rfl⟩
          have h1 : toK (ε p.fst + (toM.symm p.snd : J)) = ⟨ε p.fst, hεK⟩ := by
            have h0 := congrArg (Subtype.val : K.toSubmodule → J)
              (congrArg Prod.fst (splitEquiv.symm_apply_apply
                (⟨ε p.fst, hεK⟩,
                  (⟨(toM.symm p.snd : J), (toM.symm p.snd).property⟩ : I.toSubmodule))))
            exact Subtype.ext h0
          have hproj2 : proj (ε p.fst + (toM.symm p.snd : J)) = p.snd := by
            rw [map_add, (hext.2.2 (ε p.fst)).mp ⟨p.fst, rfl⟩, zero_add, ← htoM,
              toM.apply_symm_apply]
          exact ProdAlg.ext (by dsimp only; rw [h1, hinvK_unique _ p.fst rfl]) hproj2
        map_mul' := fun x y ↦ by
          refine ProdAlg.ext ?_ (map_mul proj x y)
          apply hext.1
          change ε (invK (toK (x * y))) = ε (invK (toK x) * invK (toK y))
          rw [map_mul, hinvK_spec, hinvK_spec, hinvK_spec]
          exact hprojK_mul x y
        map_add' := fun x y ↦ ProdAlg.ext (by
          apply hext.1
          change ε (invK (toK (x + y))) = ε (invK (toK x) + invK (toK y))
          rw [map_add, hinvK_spec, hinvK_spec, hinvK_spec]
          exact congrArg Subtype.val (map_add projK x y)) (map_add proj x y)
        map_smul' := fun r x ↦ ProdAlg.ext (by
          apply hext.1
          change ε (invK (toK (r • x))) = ε (r • invK (toK x))
          rw [map_smul, hinvK_spec, hinvK_spec]
          exact congrArg Subtype.val (map_smul projK r x)) (map_smul proj r x) }
    refine ⟨φ, fun l ↦ ?_, fun x ↦ rfl⟩
    have hlK : ε l ∈ K := NonAssocAlgebra.Ideal.mem_ker.mpr ((hext.2.2 (ε l)).mp ⟨l, rfl⟩)
    have hpk : toK (ε l) = ⟨ε l, hlK⟩ := by
      have h0 := congrArg (fun p : K.toSubmodule × I.toSubmodule ↦ (p.1 : J))
        (splitEquiv.symm_apply_apply (⟨ε l, hlK⟩, (0 : I.toSubmodule)))
      have hsp : splitEquiv (⟨ε l, hlK⟩, (0 : I.toSubmodule)) = ε l := add_zero _
      exact Subtype.ext (by simpa [toK, projK, hsp] using h0)
    exact ProdAlg.ext (by dsimp [φ]; rw [hpk, hinvK_unique _ l rfl])
      ((hext.2.2 (ε l)).mp ⟨l, rfl⟩)
  · rintro ⟨φ, hε, hproj⟩
    have hext : IsExtension ε proj := by
      refine ⟨fun a b hab ↦ ProdAlg.inl_injective (R := R) (L := L) (M := M) ?_,
        fun m ↦ ?_, fun x ↦ ?_⟩
      · rw [← hε a, ← hε b, hab]
      · refine ⟨φ.symm ⟨0, m⟩, ?_⟩
        rw [← hproj (φ.symm ⟨0, m⟩), φ.apply_symm_apply]
        rfl
      · constructor
        · rintro ⟨l, rfl⟩; rw [← hproj, hε l]; rfl
        · intro hx
          refine ⟨(φ x).fst, φ.injective ?_⟩
          change φ (ε (φ x).fst) = φ x
          rw [hε]
          exact ProdAlg.ext rfl (by rw [← hproj x] at hx; exact hx.symm)
    refine ⟨hext, ?_⟩
    let I : NonAssocAlgebra.Ideal R J :=
      NonAssocAlgebra.Ideal.comap (φ : J →ₙₐ[R] ProdAlg L M)
        (NonAssocAlgebra.Ideal.ker (ProdAlg.fstHom R L M))
    refine ⟨I, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
    constructor
    · intro x hx
      rw [Submodule.mem_inf, NonAssocAlgebra.Ideal.mem_toSubmodule,
        NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
        NonAssocAlgebra.Ideal.mem_comap, NonAssocAlgebra.Ideal.mem_ker] at hx
      change proj x = 0 ∧ (φ x).fst = 0 at hx
      apply φ.injective
      rw [map_zero]
      exact ProdAlg.ext hx.2 (by rw [← hproj x] at hx; exact hx.1)
    · intro x
      refine Submodule.mem_sup.mpr ⟨ε (φ x).fst, ?_, φ.symm ⟨0, proj x⟩, ?_, ?_⟩
      · rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker, ← hproj, hε]
        rfl
      · rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_comap,
          NonAssocAlgebra.Ideal.mem_ker]
        change (φ (φ.symm ⟨0, proj x⟩)).fst = 0
        rw [φ.apply_symm_apply]
      · apply φ.injective
        change φ (ε (φ x).fst + φ.symm ⟨0, proj x⟩) = φ x
        rw [map_add, hε, φ.apply_symm_apply]
        exact ProdAlg.ext (by simp) (by simp [← hproj x])

end Extensions

end CommJordan
