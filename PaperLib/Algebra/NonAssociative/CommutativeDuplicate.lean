module

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Etherington's Commutative Duplicate of a Non-Associative Algebra

Foundational theory of Etherington's commutative duplicate construction for non-associative
algebras over a field `K`:

1. **Commutative duplicate carrier**: `NonAssocAlgebra.duplicateIdeal K A` is the commutator
   submodule of `A ⊗[K] A` spanned by `x ⊗ₜ[K] y - y ⊗ₜ[K] x`, and
   `NonAssocAlgebra.CommutativeDuplicate K A` wraps the quotient `(A ⊗[K] A) ⧸ duplicateIdeal K A`
   together with its canonical symmetric bilinear pairing `CommutativeDuplicate.mk`.
2. **Commutative non-associative algebra structure**: When multiplication on `A` is commutative,
   `CommutativeDuplicate K A` carries a canonical commutative non-associative `K`-algebra
   multiplication satisfying `(x ⊗ₛ y) * (z ⊗ₛ w) = (x * y) ⊗ₛ (z * w)` (`mk_mul_mk`).
3. **Etherington morphism and baric inheritance**: `NonAssocAlgebra.etheringtonHom K A` is the
   canonical non-unital `K`-algebra homomorphism `CommutativeDuplicate K A →ₙₐ[K] A` sending
   `x ⊗ₛ y ↦ x * y`, and `CommutativeDuplicate.isBaric_of_isBaric` shows that the commutative
   duplicate of a commutative baric `K`-algebra is again baric.

## Main declarations

- `NonAssocAlgebra.duplicateIdeal`, `NonAssocAlgebra.duplicateIdeal_def`
- `NonAssocAlgebra.CommutativeDuplicate`, `NonAssocAlgebra.CommutativeDuplicate.equivQuotient`
- `NonAssocAlgebra.CommutativeDuplicate.mk`, `NonAssocAlgebra.CommutativeDuplicate.mk_symm`,
  `NonAssocAlgebra.CommutativeDuplicate.induction_on`,
  `NonAssocAlgebra.CommutativeDuplicate.mulOp`, `NonAssocAlgebra.CommutativeDuplicate.mk_mul_mk`
- `NonAssocAlgebra.etheringtonLinearMap`, `NonAssocAlgebra.etheringtonHom`,
  `NonAssocAlgebra.etheringtonHom_mk`
- `NonAssocAlgebra.CommutativeDuplicate.isBaric_of_isBaric`

## Source correspondence

- I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. 6 (1941),
  222–230 (`def:comm-duplicate`, `thm:comm-duplicate-alg`, `thm:comm-duplicate-baric`).
- A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer, 1980,
  Chapter 2.

## References

* Yolanda Cabrera Casado, Manuel Ladra, Andrés Pérez-Rodríguez, *Gonosomal algebras and
  operators associated to genetic systems with a single male genotype*, arXiv:2502.06299 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace NonAssocAlgebra

open Module TensorProduct

section DuplicateDef

/-- The commutator submodule `span_K {x ⊗ₜ y - y ⊗ₜ x}` of `A ⊗[K] A` defining Etherington's
commutative duplicate. -/
@[expose] noncomputable def duplicateIdeal (K : Type u) [Field K] (A : Type v)
    [AddCommGroup A] [Module K A] : Submodule K (A ⊗[K] A) :=
  Submodule.span K {z | ∃ x y : A, z = x ⊗ₜ[K] y - y ⊗ₜ[K] x}

theorem duplicateIdeal_def (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] :
    duplicateIdeal K A = Submodule.span K {z | ∃ x y : A, z = x ⊗ₜ[K] y - y ⊗ₜ[K] x} :=
  rfl

/-- Etherington's commutative duplicate `(A ⊗[K] A) ⧸ duplicateIdeal K A` of a `K`-algebra
`A`. -/
structure CommutativeDuplicate (K : Type u) [Field K] (A : Type v) [AddCommGroup A]
    [Module K A] : Type v where
  /-- Construct a `CommutativeDuplicate` element from its quotient class. -/
  ofQuotient ::
  /-- Underlying element in the quotient `(A ⊗[K] A) ⧸ duplicateIdeal K A`. -/
  toQuotient : (A ⊗[K] A) ⧸ duplicateIdeal K A

namespace CommutativeDuplicate

@[ext]
theorem ext {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {x y : CommutativeDuplicate K A} (h : x.toQuotient = y.toQuotient) : x = y := by
  cases x; cases y; congr

section LinearStructure

variable (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A]

noncomputable instance instAddCommGroup : AddCommGroup (CommutativeDuplicate K A) where
  add x y := ⟨x.toQuotient + y.toQuotient⟩
  add_assoc _ _ _ := CommutativeDuplicate.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := CommutativeDuplicate.ext (zero_add _)
  add_zero _ := CommutativeDuplicate.ext (add_zero _)
  nsmul n a := ⟨n • a.toQuotient⟩
  nsmul_zero _ := CommutativeDuplicate.ext (zero_nsmul _)
  nsmul_succ _ _ := CommutativeDuplicate.ext (succ_nsmul _ _)
  neg x := ⟨-x.toQuotient⟩
  sub x y := ⟨x.toQuotient - y.toQuotient⟩
  zsmul z a := ⟨z • a.toQuotient⟩
  zsmul_zero' _ := CommutativeDuplicate.ext (zero_zsmul _)
  zsmul_succ' n a := CommutativeDuplicate.ext (SubNegMonoid.zsmul_succ' n a.toQuotient)
  zsmul_neg' n a := CommutativeDuplicate.ext (SubNegMonoid.zsmul_neg' n a.toQuotient)
  neg_add_cancel _ := CommutativeDuplicate.ext (neg_add_cancel _)
  add_comm _ _ := CommutativeDuplicate.ext (add_comm _ _)
  sub_eq_add_neg _ _ := CommutativeDuplicate.ext (sub_eq_add_neg _ _)

noncomputable instance instModule : Module K (CommutativeDuplicate K A) where
  smul c a := ⟨c • a.toQuotient⟩
  one_smul _ := CommutativeDuplicate.ext (one_smul _ _)
  mul_smul _ _ _ := CommutativeDuplicate.ext (mul_smul _ _ _)
  smul_zero _ := CommutativeDuplicate.ext (smul_zero _)
  smul_add _ _ _ := CommutativeDuplicate.ext (smul_add _ _ _)
  add_smul _ _ _ := CommutativeDuplicate.ext (add_smul _ _ _)
  zero_smul _ := CommutativeDuplicate.ext (zero_smul K _)

@[simp]
theorem toQuotient_zero : (0 : CommutativeDuplicate K A).toQuotient = 0 :=
  rfl

@[simp]
theorem toQuotient_add (x y : CommutativeDuplicate K A) :
    (x + y).toQuotient = x.toQuotient + y.toQuotient :=
  rfl

@[simp]
theorem toQuotient_neg (x : CommutativeDuplicate K A) :
    (-x).toQuotient = -x.toQuotient :=
  rfl

@[simp]
theorem toQuotient_sub (x y : CommutativeDuplicate K A) :
    (x - y).toQuotient = x.toQuotient - y.toQuotient :=
  rfl

@[simp]
theorem toQuotient_smul (c : K) (x : CommutativeDuplicate K A) :
    (c • x).toQuotient = c • x.toQuotient :=
  rfl

/-- Canonical `K`-linear equivalence between `CommutativeDuplicate K A` and
`(A ⊗[K] A) ⧸ duplicateIdeal K A`. -/
@[expose] noncomputable def equivQuotient :
    CommutativeDuplicate K A ≃ₗ[K] ((A ⊗[K] A) ⧸ duplicateIdeal K A) where
  toFun := toQuotient
  invFun := ofQuotient
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equivQuotient_apply (x : CommutativeDuplicate K A) :
    equivQuotient K A x = x.toQuotient :=
  rfl

@[simp]
theorem equivQuotient_symm_toQuotient (q : (A ⊗[K] A) ⧸ duplicateIdeal K A) :
    ((equivQuotient K A).symm q).toQuotient = q :=
  rfl

/-- Canonical bilinear pairing `A →ₗ[K] A →ₗ[K] CommutativeDuplicate K A` sending `(x, y)` to
the class of `x ⊗ₜ[K] y`. -/
@[expose] noncomputable def mk : A →ₗ[K] A →ₗ[K] CommutativeDuplicate K A :=
  LinearMap.mk₂ K (fun x y ↦ ⟨(duplicateIdeal K A).mkQ (TensorProduct.mk K A A x y)⟩)
    (fun x₁ x₂ y ↦ CommutativeDuplicate.ext (by rw [map_add, LinearMap.add_apply, map_add]; rfl))
    (fun c x y ↦ CommutativeDuplicate.ext (by rw [map_smul, LinearMap.smul_apply, map_smul]; rfl))
    (fun x y₁ y₂ ↦ CommutativeDuplicate.ext (by rw [map_add, map_add]; rfl))
    (fun c x y ↦ CommutativeDuplicate.ext (by rw [map_smul, map_smul]; rfl))

theorem mk_def (x y : A) :
    mk K A x y = (equivQuotient K A).symm ((duplicateIdeal K A).mkQ (x ⊗ₜ[K] y)) :=
  rfl

@[simp]
theorem toQuotient_mk (x y : A) :
    (mk K A x y).toQuotient = (duplicateIdeal K A).mkQ (x ⊗ₜ[K] y) :=
  rfl

/-- Symmetry of the canonical pairing in the commutative duplicate: `mk K A x y = mk K A y x`. -/
theorem mk_symm (x y : A) : mk K A x y = mk K A y x := by
  apply CommutativeDuplicate.ext
  simp only [toQuotient_mk, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-- Induction principle for elements of `CommutativeDuplicate K A` via pure tensors
`mk K A x y`. -/
theorem induction_on {motive : CommutativeDuplicate K A → Prop}
    (mk : ∀ x y : A, motive (CommutativeDuplicate.mk K A x y))
    (add : ∀ u v : CommutativeDuplicate K A, motive u → motive v → motive (u + v))
    (z : CommutativeDuplicate K A) : motive z := by
  rcases z with ⟨q⟩
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective (duplicateIdeal K A) q
  induction t with
  | tmul x y => exact mk x y
  | add a b iha ihb =>
    have hsum : (⟨Submodule.Quotient.mk (a + b)⟩ : CommutativeDuplicate K A) =
        ⟨(duplicateIdeal K A).mkQ a⟩ + ⟨(duplicateIdeal K A).mkQ b⟩ :=
      CommutativeDuplicate.ext (by simp)
    rw [hsum]
    exact add _ _ iha ihb

end LinearStructure

section AlgebraStructure

private noncomputable def mulRightMap (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (x y : A) :
    (A ⊗[K] A) →ₗ[K] CommutativeDuplicate K A :=
  TensorProduct.lift (LinearMap.mk₂ K (fun z w ↦ mk K A (x * y) (z * w))
    (fun z₁ z₂ w ↦ by rw [add_mul, map_add])
    (fun c z w ↦ by rw [smul_mul_assoc, map_smul])
    (fun z w₁ w₂ ↦ by rw [mul_add, map_add])
    (fun c z w ↦ by rw [mul_smul_comm, map_smul]))

@[simp]
private theorem mulRightMap_tmul (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (x y z w : A) :
    mulRightMap K A x y (z ⊗ₜ[K] w) = mk K A (x * y) (z * w) :=
  rfl

private noncomputable def mulBilin (K : Type u) [Field K] (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] CommutativeDuplicate K A :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y ↦ mulRightMap K A x y)
    (fun x₁ x₂ y ↦ by
      apply TensorProduct.ext'
      intro z w
      simp [add_mul])
    (fun c x y ↦ by
      apply TensorProduct.ext'
      intro z w
      simp [smul_mul_assoc])
    (fun x y₁ y₂ ↦ by
      apply TensorProduct.ext'
      intro z w
      simp [mul_add])
    (fun c x y ↦ by
      apply TensorProduct.ext'
      intro z w
      simp [mul_smul_comm]))

@[simp]
private theorem mulBilin_tmul (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (x y z w : A) :
    mulBilin K A (x ⊗ₜ[K] y) (z ⊗ₜ[K] w) = mk K A (x * y) (z * w) :=
  rfl

private theorem mulBilin_left_mem (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)]
    {t : A ⊗[K] A} (ht : t ∈ duplicateIdeal K A) (s : A ⊗[K] A) :
    mulBilin K A t s = 0 := by
  have hle : duplicateIdeal K A ≤ (LinearMap.flip (mulBilin K A) s).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    induction s with
    | tmul z w =>
      have hcomm : x * y = y * x := Std.Commutative.comm x y
      rw [map_sub, LinearMap.sub_apply, mulBilin_tmul, mulBilin_tmul, hcomm, sub_self]
    | add a b iha ihb =>
      rw [map_add, iha, ihb, add_zero]
  exact LinearMap.mem_ker.mp (hle ht)

private theorem mulBilin_right_mem (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)]
    (t : A ⊗[K] A) {s : A ⊗[K] A} (hs : s ∈ duplicateIdeal K A) :
    mulBilin K A t s = 0 := by
  have hle : duplicateIdeal K A ≤ (mulBilin K A t).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    induction t with
    | tmul x y =>
      have hcomm : z * w = w * z := Std.Commutative.comm z w
      rw [map_sub, mulBilin_tmul, mulBilin_tmul, hcomm, sub_self]
    | add a b iha ihb =>
      rw [map_add, LinearMap.add_apply, iha, ihb, add_zero]
  exact LinearMap.mem_ker.mp (hle hs)

private noncomputable def mulOpAux (K : Type u) [Field K] (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] :
    ((A ⊗[K] A) ⧸ duplicateIdeal K A) →ₗ[K]
      ((A ⊗[K] A) ⧸ duplicateIdeal K A) →ₗ[K] CommutativeDuplicate K A :=
  Submodule.liftQ (duplicateIdeal K A)
    { toFun := fun t ↦
        Submodule.liftQ (duplicateIdeal K A) (mulBilin K A t)
          (fun _ hs ↦ LinearMap.mem_ker.mpr (mulBilin_right_mem K A t hs))
      map_add' := fun t₁ t₂ ↦ by
        apply LinearMap.ext
        intro u
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        rw [LinearMap.add_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c t ↦ by
        apply LinearMap.ext
        intro u
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        rw [RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_smul, LinearMap.smul_apply] }
    (fun t ht ↦ LinearMap.mem_ker.mpr (by
      apply LinearMap.ext
      intro u
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact mulBilin_left_mem K A ht s))

/-- Bilinear multiplication operator on `CommutativeDuplicate K A` induced by
`(x ⊗ₛ y) * (z ⊗ₛ w) = (x * y) ⊗ₛ (z * w)`. -/
noncomputable def mulOp (K : Type u) [Field K] (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] :
    CommutativeDuplicate K A →ₗ[K] CommutativeDuplicate K A →ₗ[K] CommutativeDuplicate K A where
  toFun u := (mulOpAux K A u.toQuotient).comp (equivQuotient K A).toLinearMap
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    rw [toQuotient_add, map_add]
    rfl
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    rw [toQuotient_smul, map_smul]
    rfl

private theorem mulOp_mk {K : Type u} [Field K] {A : Type v} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] (x y z w : A) :
    mulOp K A (mk K A x y) (mk K A z w) = mk K A (x * y) (z * w) := by
  simp [mulOp, mulOpAux, Submodule.mkQ_apply, Submodule.liftQ_apply]

section Instances

variable {K : Type u} [Field K] {A : Type v} [NonUnitalNonAssocRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [Std.Commutative (· * · : A → A → A)]

noncomputable instance instMul : Mul (CommutativeDuplicate K A) where
  mul u v := mulOp K A u v

@[simp]
theorem mk_mul_mk (x y z w : A) :
    mk K A x y * mk K A z w = mk K A (x * y) (z * w) :=
  mulOp_mk x y z w

noncomputable instance instNonUnitalNonAssocCommRing :
    NonUnitalNonAssocCommRing (CommutativeDuplicate K A) where
  left_distrib u v w := (mulOp K A u).map_add v w
  right_distrib u v w := LinearMap.congr_fun ((mulOp K A).map_add u v) w
  zero_mul u := LinearMap.congr_fun ((mulOp K A).map_zero) u
  mul_zero u := (mulOp K A u).map_zero
  mul_comm u v := by
    change mulOp K A u v = mulOp K A v u
    induction u using induction_on with
    | mk x y =>
      induction v using induction_on with
      | mk z w =>
        change mk K A x y * mk K A z w = mk K A z w * mk K A x y
        rw [mk_mul_mk, mk_mul_mk, mk_symm]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [(mulOp K A _).map_add, (mulOp K A).map_add, LinearMap.add_apply, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [(mulOp K A).map_add, LinearMap.add_apply, (mulOp K A _).map_add, ih₁, ih₂]

instance instIsScalarTower :
    IsScalarTower K (CommutativeDuplicate K A) (CommutativeDuplicate K A) where
  smul_assoc c u v := by
    change mulOp K A (c • u) v = c • mulOp K A u v
    exact LinearMap.congr_fun ((mulOp K A).map_smul c u) v

instance instSMulCommClass :
    SMulCommClass K (CommutativeDuplicate K A) (CommutativeDuplicate K A) where
  smul_comm c u v := by
    change c • mulOp K A u v = mulOp K A u (c • v)
    exact ((mulOp K A u).map_smul c v).symm

instance instCommutative :
    Std.Commutative (· * · : CommutativeDuplicate K A → CommutativeDuplicate K A →
      CommutativeDuplicate K A) where
  comm := mul_comm

end Instances

end AlgebraStructure

end CommutativeDuplicate

section EtheringtonMorphism

/-- Underlying `K`-linear map of `etheringtonHom K A`. -/
@[expose] noncomputable def etheringtonLinearMap (K : Type u) [Field K] (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] :
    CommutativeDuplicate K A →ₗ[K] A :=
  (Submodule.liftQ (duplicateIdeal K A)
    (TensorProduct.lift (LinearMap.mk₂ K (fun x y ↦ x * y)
      (fun x₁ x₂ y ↦ add_mul x₁ x₂ y)
      (fun c x y ↦ smul_mul_assoc c x y)
      (fun x y₁ y₂ ↦ mul_add x y₁ y₂)
      (fun c x y ↦ mul_smul_comm c x y)))
    (by
      rw [duplicateIdeal_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      have hcomm : x * y = y * x := Std.Commutative.comm x y
      change x * y - y * x = 0
      rw [hcomm, sub_self])).comp (CommutativeDuplicate.equivQuotient K A).toLinearMap

@[simp]
theorem etheringtonLinearMap_mk {K : Type u} [Field K] {A : Type v} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] (x y : A) :
    etheringtonLinearMap K A (CommutativeDuplicate.mk K A x y) = x * y := by
  simp [etheringtonLinearMap, Submodule.liftQ_apply]

/-- Etherington's canonical non-unital `K`-algebra homomorphism
`CommutativeDuplicate K A →ₙₐ[K] A` sending `x ⊗ₛ y ↦ x * y` for a commutative `K`-algebra `A`
(Etherington 1941). -/
@[expose] noncomputable def etheringtonHom (K : Type u) [Field K] (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] :
    CommutativeDuplicate K A →ₙₐ[K] A where
  toFun := etheringtonLinearMap K A
  map_zero' := (etheringtonLinearMap K A).map_zero
  map_add' := (etheringtonLinearMap K A).map_add
  map_smul' := (etheringtonLinearMap K A).map_smul
  map_mul' u v := by
    induction u using CommutativeDuplicate.induction_on with
    | mk x y =>
      induction v using CommutativeDuplicate.induction_on with
      | mk z w =>
        rw [CommutativeDuplicate.mk_mul_mk, etheringtonLinearMap_mk (K := K) (A := A),
          etheringtonLinearMap_mk (K := K) (A := A), etheringtonLinearMap_mk (K := K) (A := A)]
      | add v₁ v₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]

@[simp]
theorem etheringtonHom_mk {K : Type u} [Field K] {A : Type v} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] (x y : A) :
    etheringtonHom K A (CommutativeDuplicate.mk K A x y) = x * y :=
  etheringtonLinearMap_mk (K := K) (A := A) x y

/-- The commutative duplicate of a commutative baric `K`-algebra `A` is baric via the composite
weight homomorphism `ω ∘ etheringtonHom K A` (Etherington 1941). -/
theorem CommutativeDuplicate.isBaric_of_isBaric {K : Type u} [Field K] {A : Type v}
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] (h : NonAssocRing.IsBaric K A) :
    NonAssocRing.IsBaric K (CommutativeDuplicate K A) := by
  rw [NonAssocRing.isBaric_iff] at h ⊢
  obtain ⟨ω, hω⟩ := h
  have hex : ∃ a : A, ω a ≠ 0 := by
    by_contra! hall
    exact hω (NonUnitalAlgHom.ext hall)
  obtain ⟨a, ha⟩ := hex
  refine ⟨ω.comp (etheringtonHom K A), fun hzero ↦ ?_⟩
  have h1 : (ω.comp (etheringtonHom K A)) (CommutativeDuplicate.mk K A a a) = 0 := by
    rw [hzero]; rfl
  simp only [NonUnitalAlgHom.comp_apply, etheringtonHom_mk, map_mul] at h1
  exact mul_ne_zero ha ha h1

end EtheringtonMorphism

end DuplicateDef

end NonAssocAlgebra
