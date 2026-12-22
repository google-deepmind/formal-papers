module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.RingTheory.RotaBaxter.Basic

import Mathlib.Algebra.Polynomial.Derivation

/-!
# Rota–Baxter Operators and Deformed Double Algebras

This module develops Rota–Baxter operators of weight `w` (`PaperLib.LinearMap.IsRotaBaxterOp`,
factored onto `IsRotaBaxterOperator`), their involutive duals (`PaperLib.LinearMap.rotaBaxterDual`,
factored onto `RotaBaxter.conj`), image subalgebras and idempotent splitting
(`PaperLib.LinearMap.isRotaBaxterOp_neg_one_iff_of_idempotent`), deformed double products
(`PaperLib.LinearMap.rotaBaxterMul`, factored onto `RotaBaxter.doubleMul`), weight-zero Leibniz
and derivation criteria, polynomial integration (`PaperLib.Polynomial.formalIntegral`), and
nontrivial separation witnesses. All definitions and theorems are formalized under standard Lean
axioms.

## Main definitions

- `PaperLib.LinearMap.IsRotaBaxterOp`: Rota–Baxter operator predicate of weight `w`.
- `PaperLib.LinearMap.rotaBaxterDual`: conjugate (dual) operator `-w • id - P`.
- `PaperLib.LinearMap.IsRotaBaxterOp.rangeNonUnitalSubalgebra`,
  `PaperLib.LinearMap.IsRotaBaxterOp.dualRangeNonUnitalSubalgebra`: non-unital image subalgebras
  of `P` and its dual.
- `PaperLib.LinearMap.rotaBaxterMul`: deformed Rota–Baxter bilinear double product.
- `PaperLib.Polynomial.formalIntegral`: formal polynomial integration operator on `Polynomial R`.
- `PaperLib.LinearMap.rotaBaxterProdFst`, `PaperLib.LinearMap.rotaBaxterTrivSqZero`,
  `PaperLib.LinearMap.strictUpperTriSubalgebra`,
  `PaperLib.LinearMap.strictUpperTriRotaBaxterEquiv`: explicit separation witnesses.

## Main results

- `PaperLib.LinearMap.isRotaBaxterOp_neg_id_one`, `PaperLib.LinearMap.isRotaBaxterOp_id_neg_one`,
  `PaperLib.LinearMap.IsRotaBaxterOp.smul`, `PaperLib.LinearMap.isRotaBaxterOp_units_smul_iff`,
  `PaperLib.LinearMap.isRotaBaxterOp_neg_smul_id`, `PaperLib.LinearMap.isRotaBaxterOp_neg_iff`:
  elementary operators and scalar-weight equivariance.
- `PaperLib.LinearMap.rotaBaxterDual_dual`, `PaperLib.LinearMap.rotaBaxterDual_defect_eq`,
  `PaperLib.LinearMap.isRotaBaxterOp_rotaBaxterDual_iff`,
  `PaperLib.LinearMap.isRotaBaxterOp_id_sub_neg_one_iff`,
  `PaperLib.AlgEquiv.isRotaBaxterOp_conj_iff`: conjugate duality and algebra-equivalence
  transport.
- `PaperLib.LinearMap.isRotaBaxterOp_neg_one_iff_of_idempotent`: characterization of idempotent
  weight-`-1` operators via multiplicative closure of range and kernel.
- `PaperLib.LinearMap.IsRotaBaxterOp.map_rotaBaxterMul`,
  `PaperLib.LinearMap.IsRotaBaxterOp.rotaBaxterMul_assoc`,
  `PaperLib.LinearMap.IsRotaBaxterOp.rotaBaxterMul_self`,
  `PaperLib.LinearMap.IsRotaBaxterOp.rotaBaxterDual_rotaBaxterMul`: associativity and
  intertwining properties of the deformed double product.
- `PaperLib.LinearEquiv.isRotaBaxterOp_zero_iff_leibniz`,
  `PaperLib.LinearEquiv.not_isRotaBaxterOp_zero`,
  `PaperLib.Derivation.apply_mul_sub_apply_of_rightInverse`,
  `PaperLib.Derivation.isRotaBaxterOp_zero_of_rightInverse`,
  `PaperLib.Polynomial.isRotaBaxterOp_formalIntegral_zero`: weight-zero Leibniz inverse
  characterization, unital obstruction, derivation criterion, and formal polynomial integration.
- `PaperLib.LinearMap.exists_nontrivial_isRotaBaxterOp`,
  `PaperLib.LinearMap.exists_nontrivial_not_isRotaBaxterOp`,
  `PaperLib.LinearMap.exists_nontrivial_unital_isRotaBaxterOp_zero`,
  `PaperLib.LinearMap.exists_nontrivial_linearEquiv_isRotaBaxterOp_zero`: nontrivial positive and
  negative witnesses.

## References

- G. Baxter, *An analytic problem whose solution follows from a simple algebraic identity*,
  Pacific J. Math. **10** (1960), no. 3, 731–742, doi:10.2140/pjm.1960.10.731.
- G.-C. Rota, *Baxter algebras and combinatorial identities. I*, Bull. Amer. Math. Soc. **75**
  (1969), no. 2, 325–329, doi:10.1090/s0002-9904-1969-12156-7.
- K. Ebrahimi-Fard, *Loday-Type Algebras and the Rota–Baxter Relation*, Lett. Math. Phys.
  (2002), doi:10.1023/a:1020712215075.
- K. Uchino, *Quantum Analogy of Poisson Geometry, Related Dendriform Algebras and Rota–Baxter
  Operators*, Lett. Math. Phys. (2008), doi:10.1007/s11005-008-0259-2.
- C. Bai, O. Bellier, L. Guo, X. Ni, *Splitting of Operations, Manin Products, and Rota–Baxter
  Operators*, Int. Math. Res. Not. (2013), doi:10.1093/imrn/rnr266.
- A. Das, *Deformations of associative Rota-Baxter operators*, J. Algebra (2020),
  doi:10.1016/j.jalgebra.2020.05.016.
- J.-L. Loday, B. Vallette, *Algebraic Operads*, Springer (2012), ISBN 978-3-642-30361-6,
  doi:10.1007/978-3-642-30362-3.
* Sylvain Attan, *Representations and O-operators of Hom-(pre)-Jacobi-Jordan algebras*,
  arXiv:2105.14650 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace LinearMap

section SemiringDefs

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An $R$-linear endomorphism $P : A \to_R A$ of a non-unital, non-associative $R$-algebra $A$ is
a Rota–Baxter operator of weight $w \in R$ if
$P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$ for all $x, y \in A$, factored onto
`IsRotaBaxterOperator`. -/
@[expose] def IsRotaBaxterOp (P : A →ₗ[R] A) (w : R) : Prop :=
  IsRotaBaxterOperator w P

/-- Definitional equality for `PaperLib.LinearMap.IsRotaBaxterOp`. -/
lemma isRotaBaxterOp_def (P : A →ₗ[R] A) (w : R) :
    IsRotaBaxterOp P w = ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  by rfl

/-- Unfolding equivalence characterizing `PaperLib.LinearMap.IsRotaBaxterOp`. -/
@[grind =]
lemma isRotaBaxterOp_iff {P : A →ₗ[R] A} {w : R} :
    IsRotaBaxterOp P w ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  Iff.rfl

/-- Applying the Rota–Baxter identity of weight $w$ to elements $x, y \in A$. -/
lemma IsRotaBaxterOp.map_mul_eq {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w) (x y : A) :
    P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  hP x y

/-- The zero $R$-linear endomorphism is a Rota–Baxter operator of every weight $w \in R$. -/
theorem IsRotaBaxterOp.zero (w : R) : IsRotaBaxterOp (0 : A →ₗ[R] A) w :=
  isRotaBaxterOperator_zero w

end SemiringDefs

section RingId

variable {R A : Type*} [Ring R] [NonUnitalNonAssocRing A] [Module R A]

/-- On a non-unital, non-associative ring module, $-\mathrm{id}$ is a Rota–Baxter operator of
weight $1$. -/
theorem isRotaBaxterOp_neg_id_one :
    IsRotaBaxterOp (-(_root_.LinearMap.id : A →ₗ[R] A)) (1 : R) := fun x y ↦ by
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.id_coe, _root_.id, neg_mul, mul_neg,
    one_smul]
  abel

/-- On a non-unital, non-associative ring module, $\mathrm{id}$ is a Rota–Baxter operator of
weight $-1$. -/
theorem isRotaBaxterOp_id_neg_one :
    IsRotaBaxterOp (_root_.LinearMap.id : A →ₗ[R] A) (-1 : R) :=
  isRotaBaxterOperator_neg_one_of_idempotent_mul _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)

end RingId

section Dual

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The Rota–Baxter dual of an $R$-linear endomorphism $P : A \to_R A$ at weight $w \in R$,
defined by $Q = -w \cdot \mathrm{id} - P$ and factored onto `RotaBaxter.conj`. -/
def rotaBaxterDual (P : A →ₗ[R] A) (w : R) : A →ₗ[R] A :=
  RotaBaxter.conj w P

/-- Definitional equality for `PaperLib.LinearMap.rotaBaxterDual`. -/
lemma rotaBaxterDual_def (P : A →ₗ[R] A) (w : R) :
    rotaBaxterDual P w = -w • (_root_.LinearMap.id : A →ₗ[R] A) - P := by
  ext x; simp [rotaBaxterDual, RotaBaxter.conj_apply, neg_smul]

/-- Pointwise evaluation formula for `PaperLib.LinearMap.rotaBaxterDual`. -/
@[simp, grind =]
lemma rotaBaxterDual_apply (P : A →ₗ[R] A) (w : R) (x : A) :
    rotaBaxterDual P w x = -(w • x) - P x :=
  RotaBaxter.conj_apply w P x

/-- Taking the Rota–Baxter dual at weight $w$ twice recovers the original operator $P$. -/
@[simp, grind =]
theorem rotaBaxterDual_dual (P : A →ₗ[R] A) (w : R) :
    rotaBaxterDual (rotaBaxterDual P w) w = P :=
  RotaBaxter.conj_conj w P

/-- The Rota–Baxter dual of the zero operator at weight $w$ is $-w \cdot \mathrm{id}$. -/
@[simp, grind =]
theorem zero_rotaBaxterDual (w : R) :
    rotaBaxterDual (0 : A →ₗ[R] A) w = -w • (_root_.LinearMap.id : A →ₗ[R] A) := by
  ext x; simp

/-- At weight $0$, the Rota–Baxter dual of $P$ is $-P$. -/
@[simp, grind =]
theorem rotaBaxterDual_zero (P : A →ₗ[R] A) : rotaBaxterDual P 0 = -P := by
  ext x; simp

end Dual

section Smul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Scaling a Rota–Baxter operator $P$ of weight $w$ by $c \in R$ produces a Rota–Baxter operator
$c \cdot P$ of weight $c w$. -/
theorem IsRotaBaxterOp.smul {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w) (c : R) :
    IsRotaBaxterOp (c • P) (c * w) :=
  IsRotaBaxterOperator.smul hP c

/-- Scaling by a unit $u \in R^\times$ preserves the Rota–Baxter condition if and only if the
original operator satisfies it at the unscaled weight. -/
theorem isRotaBaxterOp_units_smul_iff {P : A →ₗ[R] A} {w : R} (u : Rˣ) :
    IsRotaBaxterOp ((u : R) • P) ((u : R) * w) ↔ IsRotaBaxterOp P w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  have h' := h.smul ((u⁻¹ : Rˣ) : R)
  rwa [smul_smul, Units.inv_mul, one_smul, ← mul_assoc, Units.inv_mul, one_mul] at h'

end Smul

section Subalgebra

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- The image $\mathrm{range}(P)$ of a Rota–Baxter operator $P : A \to_R A$ of weight $w$ bundled
as a `NonUnitalSubalgebra R A`. -/
def IsRotaBaxterOp.rangeNonUnitalSubalgebra {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w) :
    NonUnitalSubalgebra R A where
  toSubmodule := _root_.LinearMap.range P
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨P x * y + x * P y + w • (x * y), (hP.map_mul_eq x y).symm⟩

/-- Membership in `PaperLib.LinearMap.IsRotaBaxterOp.rangeNonUnitalSubalgebra` is membership in
`LinearMap.range`. -/
@[simp, grind =]
lemma IsRotaBaxterOp.mem_rangeNonUnitalSubalgebra_iff {P : A →ₗ[R] A} {w : R}
    (hP : IsRotaBaxterOp P w) {x : A} :
    x ∈ hP.rangeNonUnitalSubalgebra ↔ x ∈ _root_.LinearMap.range P :=
  Iff.rfl

end Subalgebra

section IdempotentSplit

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An idempotent linear endomorphism $P : A \to_R A$ ($P \circ P = P$) is a Rota–Baxter operator
of weight $-1$ if and only if both $\mathrm{range}(P)$ and $\ker(P)$ are closed under
multiplication. -/
theorem isRotaBaxterOp_neg_one_iff_of_idempotent {P : A →ₗ[R] A} (hP : P ∘ₗ P = P) :
    IsRotaBaxterOp P (-1 : R) ↔
      (∀ x ∈ _root_.LinearMap.range P, ∀ y ∈ _root_.LinearMap.range P,
        x * y ∈ _root_.LinearMap.range P) ∧
        (∀ x ∈ _root_.LinearMap.ker P, ∀ y ∈ _root_.LinearMap.ker P,
          x * y ∈ _root_.LinearMap.ker P) := by
  have hP_idem : ∀ z : A, P (P z) = P z := fun z ↦ _root_.LinearMap.congr_fun hP z
  constructor
  · intro hRB
    refine ⟨fun x hx y hy ↦ hRB.rangeNonUnitalSubalgebra.mul_mem hx hy, fun x hx y hy ↦ ?_⟩
    rw [_root_.LinearMap.mem_ker] at hx hy ⊢
    have hxy := hRB.map_mul_eq x y
    rw [hx, hy, zero_mul, zero_mul, mul_zero, add_zero, zero_add, neg_one_smul, map_neg] at hxy
    exact neg_eq_zero.mp hxy.symm
  · rintro ⟨hrange, hker⟩ x y
    have hkx : x - P x ∈ _root_.LinearMap.ker P := by simp [_root_.LinearMap.mem_ker, hP_idem]
    have hky : y - P y ∈ _root_.LinearMap.ker P := by simp [_root_.LinearMap.mem_ker, hP_idem]
    have hkxy : P ((x - P x) * (y - P y)) = 0 := hker _ hkx _ hky
    obtain ⟨z, hz⟩ := hrange (P x) ⟨x, rfl⟩ (P y) ⟨y, rfl⟩
    have hexp : (x - P x) * (y - P y) =
        P x * P y - (P x * y + x * P y + (-1 : R) • (x * y)) := by
      rw [sub_mul, mul_sub, mul_sub, neg_one_smul]; abel
    have hPz : P (P x * P y) = P x * P y := by rw [← hz, hP_idem]
    rw [hexp, map_sub, hPz, sub_eq_zero] at hkxy
    exact hkxy

end IdempotentSplit

section Duality

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- For every scalar $w \in R$, $-w \cdot \mathrm{id}$ is a Rota–Baxter operator of weight $w$. -/
theorem isRotaBaxterOp_neg_smul_id (w : R) :
    IsRotaBaxterOp (-w • (_root_.LinearMap.id : A →ₗ[R] A)) w :=
  isRotaBaxterOperator_neg_smul_id w

/-- Negating an operator and its weight simultaneously preserves the Rota–Baxter condition. -/
theorem isRotaBaxterOp_neg_iff {P : A →ₗ[R] A} {w : R} :
    IsRotaBaxterOp (-P) (-w) ↔ IsRotaBaxterOp P w := by
  simpa using isRotaBaxterOp_units_smul_iff (P := P) (w := w) (-1 : Rˣ)

/-- The Rota–Baxter defect of the dual operator $Q = -w \cdot \mathrm{id} - P$ coincides
identically with the Rota–Baxter defect of $P$ at weight $w$. -/
theorem rotaBaxterDual_defect_eq (P : A →ₗ[R] A) (w : R) (x y : A) :
    rotaBaxterDual P w x * rotaBaxterDual P w y -
        rotaBaxterDual P w
          (rotaBaxterDual P w x * y + x * rotaBaxterDual P w y + w • (x * y)) =
      P x * P y - P (P x * y + x * P y + w • (x * y)) := by
  simp only [rotaBaxterDual_apply, map_add, map_smul, sub_eq_add_neg, add_mul, mul_add, neg_mul,
    mul_neg, neg_neg, neg_add_rev, map_neg, smul_add, smul_neg, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  abel

/-- An operator $P$ is Rota–Baxter of weight $w$ if and only if its Rota–Baxter dual
$Q = -w \cdot \mathrm{id} - P$ is Rota–Baxter of weight $w$. -/
theorem isRotaBaxterOp_rotaBaxterDual_iff {P : A →ₗ[R] A} {w : R} :
    IsRotaBaxterOp (rotaBaxterDual P w) w ↔ IsRotaBaxterOp P w :=
  isRotaBaxterOperator_conj_iff w P

/-- Specialization of Rota–Baxter duality to weight $-1$: $\mathrm{id} - P$ is Rota–Baxter of
weight $-1$ if and only if $P$ is Rota–Baxter of weight $-1$. -/
theorem isRotaBaxterOp_id_sub_neg_one_iff {P : A →ₗ[R] A} :
    IsRotaBaxterOp (_root_.LinearMap.id - P) (-1 : R) ↔ IsRotaBaxterOp P (-1 : R) := by
  rw [← RotaBaxter.conj_neg_one P]
  exact isRotaBaxterOperator_conj_iff (-1 : R) P

/-- The image $\mathrm{range}(-w \cdot \mathrm{id} - P)$ of the Rota–Baxter dual of a Rota–Baxter
operator $P$ bundled as a `NonUnitalSubalgebra R A`. -/
def IsRotaBaxterOp.dualRangeNonUnitalSubalgebra {P : A →ₗ[R] A} {w : R}
    (hP : IsRotaBaxterOp P w) : NonUnitalSubalgebra R A :=
  (isRotaBaxterOp_rotaBaxterDual_iff.mpr hP).rangeNonUnitalSubalgebra

/-- Membership in `PaperLib.LinearMap.IsRotaBaxterOp.dualRangeNonUnitalSubalgebra` is membership in
the dual range. -/
@[simp, grind =]
lemma IsRotaBaxterOp.mem_dualRangeNonUnitalSubalgebra_iff {P : A →ₗ[R] A} {w : R}
    (hP : IsRotaBaxterOp P w) {x : A} :
    x ∈ hP.dualRangeNonUnitalSubalgebra ↔ x ∈ _root_.LinearMap.range (rotaBaxterDual P w) :=
  Iff.rfl

end Duality

section DoubleProduct

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The deformed Rota–Baxter bilinear double product
$x \star_w y = P(x) y + x P(y) + w \cdot (x y)$ associated to $P : A \to_R A$ and $w \in R$,
factored onto `RotaBaxter.doubleMul`. -/
def rotaBaxterMul (P : A →ₗ[R] A) (w : R) : A →ₗ[R] A →ₗ[R] A :=
  RotaBaxter.doubleMul w P

/-- Definitional equality for `PaperLib.LinearMap.rotaBaxterMul`. -/
lemma rotaBaxterMul_def (P : A →ₗ[R] A) (w : R) :
    rotaBaxterMul P w =
      _root_.LinearMap.mk₂ R (fun x y ↦ P x * y + x * P y + w • (x * y))
        (fun x₁ x₂ y ↦ by simp only [map_add, add_mul, smul_add]; abel)
        (fun c x y ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_smul, mul_comm c w])
        (fun x y₁ y₂ ↦ by simp only [map_add, mul_add, smul_add]; abel)
        (fun c x y ↦ by
          simp only [map_smul, mul_smul_comm, smul_add, smul_smul, mul_comm c w]) := by
  ext x y
  simp [rotaBaxterMul, RotaBaxter.doubleMul_apply]

/-- Evaluation formula for the deformed Rota–Baxter double product
`PaperLib.LinearMap.rotaBaxterMul`. -/
@[simp, grind =]
lemma rotaBaxterMul_apply (P : A →ₗ[R] A) (w : R) (x y : A) :
    rotaBaxterMul P w x y = P x * y + x * P y + w • (x * y) :=
  RotaBaxter.doubleMul_apply w P x y

/-- A Rota–Baxter operator $P$ intertwines its deformed double product with the ambient
multiplication: $P(x \star_w y) = P(x) P(y)$. -/
theorem IsRotaBaxterOp.map_rotaBaxterMul {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w)
    (x y : A) : P (rotaBaxterMul P w x y) = P x * P y :=
  hP.map_doubleMul x y

/-- For a Rota–Baxter operator $P$ of weight $w$ on a non-unital associative algebra $A$, the
deformed double product $\star_w$ is associative. -/
theorem IsRotaBaxterOp.rotaBaxterMul_assoc {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w)
    (x y z : A) :
    rotaBaxterMul P w (rotaBaxterMul P w x y) z =
      rotaBaxterMul P w x (rotaBaxterMul P w y z) :=
  hP.doubleMul_assoc x y z

/-- A Rota–Baxter operator $P$ of weight $w$ remains a Rota–Baxter operator of weight $w$ with
respect to its own deformed double product $\star_w$. -/
theorem IsRotaBaxterOp.rotaBaxterMul_self {P : A →ₗ[R] A} {w : R} (hP : IsRotaBaxterOp P w)
    (x y : A) :
    rotaBaxterMul P w (P x) (P y) =
      P (rotaBaxterMul P w (P x) y + rotaBaxterMul P w x (P y) +
        w • rotaBaxterMul P w x y) :=
  hP.doubleMul_self x y

end DoubleProduct

section DoubleProductDual

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Minus the Rota–Baxter dual $-Q$ intertwines the deformed double product with the ambient
multiplication: $Q(x \star_w y) = -(Q(x) Q(y))$. -/
theorem IsRotaBaxterOp.rotaBaxterDual_rotaBaxterMul {P : A →ₗ[R] A} {w : R}
    (hP : IsRotaBaxterOp P w) (x y : A) :
    rotaBaxterDual P w (rotaBaxterMul P w x y) =
      -(rotaBaxterDual P w x * rotaBaxterDual P w y) :=
  hP.conj_doubleMul x y

end DoubleProductDual

end LinearMap

namespace AlgEquiv

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

private lemma isRotaBaxterOp_conj (e : A ≃ₐ[R] B) {P : A →ₗ[R] A} {w : R}
    (h : LinearMap.IsRotaBaxterOp P w) :
    LinearMap.IsRotaBaxterOp (e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap) w := fun x y ↦ by
  simp only [_root_.LinearMap.comp_apply, _root_.AlgEquiv.toLinearMap_apply]
  rw [← map_mul e, h.map_mul_eq]
  congr 2
  simp [map_add, map_mul, map_smul]

/-- Conjugating an $R$-linear endomorphism $P : A \to_R A$ by an $R$-algebra isomorphism
$e : A \simeq_{\mathrm{alg}} B$ preserves the Rota–Baxter condition of weight $w$. -/
theorem isRotaBaxterOp_conj_iff (e : A ≃ₐ[R] B) {P : A →ₗ[R] A} {w : R} :
    LinearMap.IsRotaBaxterOp (e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap) w ↔
      LinearMap.IsRotaBaxterOp P w := by
  refine ⟨fun h ↦ ?_, isRotaBaxterOp_conj e⟩
  have h' := isRotaBaxterOp_conj e.symm h
  have heq : e.symm.toLinearMap ∘ₗ (e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap) ∘ₗ
      e.symm.symm.toLinearMap = P := by ext x; simp
  rwa [heq] at h'

end AlgEquiv

namespace LinearEquiv

section Leibniz

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An $R$-linear automorphism $e : A \simeq_R A$ is a Rota–Baxter operator of weight $0$ if and
only if its inverse $e^{-1}$ satisfies the derivation Leibniz identity
$e^{-1}(u v) = u e^{-1}(v) + e^{-1}(u) v$ for all $u, v \in A$. -/
theorem isRotaBaxterOp_zero_iff_leibniz (e : A ≃ₗ[R] A) :
    LinearMap.IsRotaBaxterOp e.toLinearMap 0 ↔
      ∀ u v : A, e.symm (u * v) = u * e.symm v + e.symm u * v := by
  refine ⟨fun h u v ↦ ?_, fun h x y ↦ ?_⟩
  · have huv := h (e.symm u) (e.symm v)
    simp only [LinearEquiv.coe_toLinearMap, _root_.LinearEquiv.apply_symm_apply, zero_smul,
      add_zero] at huv
    rw [e.symm_apply_eq, huv, add_comm]
  · simp only [LinearEquiv.coe_toLinearMap, zero_smul, add_zero]
    apply e.symm.injective
    rw [_root_.LinearEquiv.symm_apply_apply, h (e x) (e y), _root_.LinearEquiv.symm_apply_apply,
      _root_.LinearEquiv.symm_apply_apply, add_comm]

end Leibniz

section Obstruction

variable {R A : Type*} [Semiring R] [NonAssocSemiring A] [IsCancelAdd A] [Nontrivial A] [Module R A]

/-- On a nontrivial unital non-associative semiring with cancellative addition, no $R$-linear
automorphism is a Rota–Baxter operator of weight $0$. -/
theorem not_isRotaBaxterOp_zero (e : A ≃ₗ[R] A) :
    ¬ LinearMap.IsRotaBaxterOp e.toLinearMap 0 := by
  rw [isRotaBaxterOp_zero_iff_leibniz]
  intro h
  have h1 : e.symm 1 + 0 = e.symm 1 + e.symm 1 := by
    simpa only [one_mul, mul_one, add_zero] using h 1 1
  exact one_ne_zero (e.symm.map_eq_zero_iff.mp (add_left_cancel h1).symm)

end Obstruction

end LinearEquiv

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- If $P : A \to_R A$ is a linear right inverse to a derivation $D : \mathrm{Der}_R(A, A)$
($D(P(x)) = x$), then $D$ annihilates every weight-zero Rota–Baxter defect
$P(x) P(y) - P(P(x) y + x P(y))$. -/
theorem apply_mul_sub_apply_of_rightInverse (D : _root_.Derivation R A A) {P : A →ₗ[R] A}
    (hDP : ∀ x, D (P x) = x) (x y : A) :
    D (P x * P y - P (P x * y + x * P y)) = 0 := by
  rw [map_sub, D.leibniz, hDP, hDP, hDP]; ring

/-- If $P : A \to_R A$ is a linear right inverse to a derivation $D : \mathrm{Der}_R(A, A)$ whose
image lies in the kernel of an algebra endomorphism $\varepsilon : A \to_{\mathrm{alg}} A$ that
separates $\ker(D)$ ($\ker(D) \cap \ker(\varepsilon) = 0$), then $P$ is a Rota–Baxter operator of
weight $0$. -/
theorem isRotaBaxterOp_zero_of_rightInverse (D : _root_.Derivation R A A) {P : A →ₗ[R] A}
    {ε : A →ₐ[R] A} (hDP : ∀ x, D (P x) = x) (hεP : ∀ x, ε (P x) = 0)
    (hker : ∀ z, D z = 0 → ε z = 0 → z = 0) :
    LinearMap.IsRotaBaxterOp P 0 := fun x y ↦ by
  rw [zero_smul, add_zero, ← sub_eq_zero]
  refine hker _ (apply_mul_sub_apply_of_rightInverse D hDP x y) ?_
  rw [map_sub, map_mul, hεP x, hεP (P x * y + x * P y), zero_mul, sub_self]

end Derivation

namespace Polynomial

section FormalIntegral

open _root_.Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal polynomial integration over a commutative $\mathbb{Q}$-algebra $R$, sending $X^n$ to
$(n + 1)^{-1} X^{n+1}$ with zero constant term. -/
noncomputable def formalIntegral : _root_.Polynomial R →ₗ[R] _root_.Polynomial R :=
  lsum fun n ↦
    (monomial (n + 1)).comp (_root_.LinearMap.mulLeft R (algebraMap ℚ R (n + 1 : ℚ)⁻¹))

/-- Definitional equality for `PaperLib.Polynomial.formalIntegral`. -/
lemma formalIntegral_def :
    formalIntegral (R := R) =
      lsum fun n ↦
        (monomial (n + 1)).comp (_root_.LinearMap.mulLeft R (algebraMap ℚ R (n + 1 : ℚ)⁻¹)) :=
  by rfl

/-- Action of `PaperLib.Polynomial.formalIntegral` on a monomial $a X^n$. -/
@[simp, grind =]
lemma formalIntegral_monomial (n : ℕ) (a : R) :
    formalIntegral (monomial n a) = monomial (n + 1) (algebraMap ℚ R (n + 1 : ℚ)⁻¹ * a) := by
  simp [formalIntegral]

/-- Action of `PaperLib.Polynomial.formalIntegral` on a pure power $X^n$. -/
@[simp, grind =]
lemma formalIntegral_X_pow (n : ℕ) :
    formalIntegral (X ^ n : _root_.Polynomial R) =
      algebraMap ℚ R (n + 1 : ℚ)⁻¹ • X ^ (n + 1) := by
  rw [← monomial_one_right_eq_X_pow, formalIntegral_monomial, mul_one,
    ← C_mul_X_pow_eq_monomial, Algebra.smul_def]
  rfl

/-- Formal differentiation is a left inverse to `PaperLib.Polynomial.formalIntegral`. -/
@[simp]
theorem derivative_formalIntegral (p : _root_.Polynomial R) :
    (formalIntegral p).derivative = p := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [formalIntegral_monomial, derivative_monomial_succ]
    have hq : (n + 1 : ℚ) ≠ 0 := by positivity
    have h1 : algebraMap ℚ R (n + 1 : ℚ)⁻¹ * a * (n + 1 : R) = a := by
      calc algebraMap ℚ R (n + 1 : ℚ)⁻¹ * a * (n + 1 : R)
          = a * (algebraMap ℚ R (n + 1 : ℚ)⁻¹ * algebraMap ℚ R (n + 1 : ℚ)) := by
              simp [mul_comm, mul_left_comm]
        _ = a * algebraMap ℚ R ((n + 1 : ℚ)⁻¹ * (n + 1 : ℚ)) := by rw [← map_mul]
        _ = a := by simp [inv_mul_cancel₀ hq]
    rw [h1]

/-- Every formal polynomial integral vanishes at $0$. -/
@[simp]
theorem eval_zero_formalIntegral (p : _root_.Polynomial R) :
    (formalIntegral p).eval 0 = 0 := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [formalIntegral_monomial]

/-- Formal polynomial integration on $R[X]$ over a commutative $\mathbb{Q}$-algebra $R$ is a
Rota–Baxter operator of weight $0$ (integration by parts). -/
theorem isRotaBaxterOp_formalIntegral_zero :
    LinearMap.IsRotaBaxterOp (formalIntegral (R := R)) 0 := by
  refine Derivation.isRotaBaxterOp_zero_of_rightInverse
    (D := derivative') (P := formalIntegral) (ε := CAlgHom.comp (aeval (0 : R)))
    derivative_formalIntegral (fun p ↦ by simp) (fun z hz hε ↦ ?_)
  ext n
  cases n with
  | zero =>
    have h0 : eval 0 z = 0 := by
      simpa [aeval_def] using congr_arg (fun q ↦ q.coeff 0) hε
    rwa [coeff_zero_eq_eval_zero]
  | succ n =>
    have hcoeff : z.derivative.coeff n = 0 := by rw [← derivative'_apply, hz, coeff_zero]
    rw [coeff_derivative] at hcoeff
    have hq : (n + 1 : ℚ) ≠ 0 := by positivity
    have hinv : (n + 1 : R) * algebraMap ℚ R (n + 1 : ℚ)⁻¹ = 1 := by
      have hn : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
      rw [hn, ← map_mul, mul_inv_cancel₀ hq, map_one]
    have hcoeff' : z.coeff (n + 1) * (n + 1 : R) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using hcoeff
    calc z.coeff (n + 1)
        = z.coeff (n + 1) * ((n + 1 : R) * algebraMap ℚ R (n + 1 : ℚ)⁻¹) := by rw [hinv, mul_one]
      _ = (z.coeff (n + 1) * (n + 1 : R)) * algebraMap ℚ R (n + 1 : ℚ)⁻¹ := by rw [mul_assoc]
      _ = 0 := by rw [hcoeff', zero_mul]

end FormalIntegral

end Polynomial

namespace LinearMap

section SeparationWitnesses

/-- Coordinate projection $(a, b) \mapsto (a, 0)$ on $\mathbb{Z} \times \mathbb{Z}$, factored onto
`RotaBaxter.fstProjProd`. -/
def rotaBaxterProdFst : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ :=
  RotaBaxter.fstProjProd ℤ

/-- Definitional equality for `PaperLib.LinearMap.rotaBaxterProdFst`. -/
lemma rotaBaxterProdFst_def :
    rotaBaxterProdFst = (_root_.LinearMap.inl ℤ ℤ ℤ).comp (_root_.LinearMap.fst ℤ ℤ ℤ) :=
  RotaBaxter.fstProjProd_def ℤ

/-- Pointwise evaluation of `PaperLib.LinearMap.rotaBaxterProdFst` on a pair
$x \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
lemma rotaBaxterProdFst_apply (x : ℤ × ℤ) : rotaBaxterProdFst x = (x.1, 0) :=
  RotaBaxter.fstProjProd_apply ℤ x

/-- Coordinate projection on $\mathbb{Z} \times \mathbb{Z}$ is a Rota–Baxter operator of weight
$-1$. -/
theorem isRotaBaxterOp_rotaBaxterProdFst :
    IsRotaBaxterOp rotaBaxterProdFst (-1 : ℤ) :=
  RotaBaxter.isRotaBaxterOperator_fstProjProd ℤ

/-- Coordinate projection on $\mathbb{Z} \times \mathbb{Z}$ is not a Rota–Baxter operator of
weight $0$. -/
theorem not_isRotaBaxterOp_rotaBaxterProdFst :
    ¬ IsRotaBaxterOp rotaBaxterProdFst (0 : ℤ) := fun h ↦ by
  have h1 := congr_arg Prod.fst (h (1, 0) (1, 0))
  simp at h1

/-- Positive nontrivial witness: there exists a nontrivial $\mathbb{Z}$-algebra carrying a nonzero
Rota–Baxter operator of weight $-1$. -/
theorem exists_nontrivial_isRotaBaxterOp :
    ∃ (A : Type) (_ : CommRing A) (P : A →ₗ[ℤ] A),
      Nontrivial A ∧ P ≠ 0 ∧ IsRotaBaxterOp P (-1 : ℤ) := by
  refine ⟨ℤ × ℤ, inferInstance, rotaBaxterProdFst, inferInstance, fun h ↦ ?_,
    isRotaBaxterOp_rotaBaxterProdFst⟩
  have h1 := congr_arg Prod.fst (_root_.LinearMap.congr_fun h (1, 0))
  simp at h1

/-- Negative nontrivial witness: there exists a nontrivial $\mathbb{Z}$-algebra endomorphism failing
the weight-$0$ Rota–Baxter identity. -/
theorem exists_nontrivial_not_isRotaBaxterOp :
    ∃ (A : Type) (_ : CommRing A) (P : A →ₗ[ℤ] A),
      Nontrivial A ∧ ¬ IsRotaBaxterOp P (0 : ℤ) :=
  ⟨ℤ × ℤ, inferInstance, rotaBaxterProdFst, inferInstance, not_isRotaBaxterOp_rotaBaxterProdFst⟩

/-- The $\mathbb{Z}$-linear operator $a + \varepsilon b \mapsto \varepsilon a$ on the trivial
square-zero extension $\mathbb{Z} \oplus \varepsilon \mathbb{Z}$, factored onto
`RotaBaxter.dualEpsOp`. -/
def rotaBaxterTrivSqZero : TrivSqZeroExt ℤ ℤ →ₗ[ℤ] TrivSqZeroExt ℤ ℤ :=
  RotaBaxter.dualEpsOp ℤ

/-- Definitional equality for `PaperLib.LinearMap.rotaBaxterTrivSqZero`. -/
lemma rotaBaxterTrivSqZero_def :
    rotaBaxterTrivSqZero =
      (TrivSqZeroExt.inrHom ℤ ℤ).comp (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap :=
  RotaBaxter.dualEpsOp_def ℤ

/-- Pointwise evaluation of `PaperLib.LinearMap.rotaBaxterTrivSqZero` on an element of
`TrivSqZeroExt ℤ ℤ`. -/
@[simp, grind =]
lemma rotaBaxterTrivSqZero_apply (x : TrivSqZeroExt ℤ ℤ) :
    rotaBaxterTrivSqZero x = TrivSqZeroExt.inr x.fst := by
  ext <;> simp [rotaBaxterTrivSqZero, RotaBaxter.dualEpsOp_fst, RotaBaxter.dualEpsOp_snd]

/-- The operator `PaperLib.LinearMap.rotaBaxterTrivSqZero` on
$\mathbb{Z} \oplus \varepsilon \mathbb{Z}$ is nonzero. -/
theorem rotaBaxterTrivSqZero_ne_zero : rotaBaxterTrivSqZero ≠ 0 := fun h ↦ by
  have h1 := congr_arg TrivSqZeroExt.snd (_root_.LinearMap.congr_fun h 1)
  simp at h1

/-- On the unital ring $\mathbb{Z} \oplus \varepsilon \mathbb{Z}$,
`PaperLib.LinearMap.rotaBaxterTrivSqZero` is a nonzero Rota–Baxter operator of weight $0$. -/
theorem isRotaBaxterOp_rotaBaxterTrivSqZero :
    IsRotaBaxterOp rotaBaxterTrivSqZero (0 : ℤ) :=
  RotaBaxter.isRotaBaxterOperator_dualEpsOp ℤ

/-- Nontrivial unital witness: a nontrivial unital commutative ring admits a nonzero Rota–Baxter
operator of weight $0$ (demonstrating sharpness of the invertibility hypothesis in
`PaperLib.LinearEquiv.not_isRotaBaxterOp_zero`). -/
theorem exists_nontrivial_unital_isRotaBaxterOp_zero :
    ∃ (A : Type) (_ : CommRing A) (P : A →ₗ[ℤ] A),
      Nontrivial A ∧ P ≠ 0 ∧ IsRotaBaxterOp P (0 : ℤ) :=
  ⟨TrivSqZeroExt ℤ ℤ, inferInstance, rotaBaxterTrivSqZero, inferInstance,
    rotaBaxterTrivSqZero_ne_zero, isRotaBaxterOp_rotaBaxterTrivSqZero⟩

/-- The non-unital $\mathbb{Q}$-subalgebra of strictly upper-triangular $3 \times 3$ matrices over
$\mathbb{Q}$. -/
def strictUpperTriSubalgebra : NonUnitalSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {M | ∀ i j : Fin 3, j ≤ i → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (le_trans hij (le_of_lt hik)), mul_zero]
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]

/-- Membership criterion for `PaperLib.LinearMap.strictUpperTriSubalgebra`: a $3 \times 3$
rational matrix belongs to the subalgebra if and only if all entries on or below the main diagonal
vanish. -/
@[grind =]
lemma mem_strictUpperTriSubalgebra_iff {M : Matrix (Fin 3) (Fin 3) ℚ} :
    M ∈ strictUpperTriSubalgebra ↔ ∀ i j : Fin 3, j ≤ i → M i j = 0 :=
  Iff.rfl

private lemma strictUpperTri_mul_apply (u v : strictUpperTriSubalgebra) (i j : Fin 3) :
    (u * v).val i j = if i = 0 ∧ j = 2 then u.val 0 1 * v.val 1 2 else 0 := by
  have hu := u.property
  have hv := v.property
  have hmul : (u * v).val i j =
      u.val i 0 * v.val 0 j + u.val i 1 * v.val 1 j + u.val i 2 * v.val 2 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hmul]
  fin_cases i <;> fin_cases j <;>
    simp [hu 0 0 (by decide), hu 1 0 (by decide), hu 1 1 (by decide),
      hu 2 0 (by decide), hu 2 1 (by decide), hu 2 2 (by decide),
      hv 0 0 (by decide), hv 1 0 (by decide), hv 1 1 (by decide),
      hv 2 0 (by decide), hv 2 1 (by decide), hv 2 2 (by decide)]

/-- `PaperLib.LinearMap.strictUpperTriSubalgebra` is nontrivial. -/
instance instNontrivialStrictUpperTriSubalgebra : Nontrivial strictUpperTriSubalgebra := by
  refine ⟨⟨0, strictUpperTriSubalgebra.zero_mem⟩,
    ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun i j hij ↦ ?_⟩, fun h ↦ ?_⟩
  · simp only [Matrix.of_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
  · have h01 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1; simp at h01

/-- Multiplication on `PaperLib.LinearMap.strictUpperTriSubalgebra` is non-trivial
($E_{01} E_{12} = E_{02} \ne 0$). -/
theorem exists_mul_ne_zero_strictUpperTriSubalgebra :
    ∃ x y : strictUpperTriSubalgebra, x * y ≠ 0 := by
  refine ⟨⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun i j hij ↦ ?_⟩,
    ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0, fun i j hij ↦ ?_⟩, fun h ↦ ?_⟩
  · simp only [Matrix.of_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
  · simp only [Matrix.of_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
  · have h02 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 2
    rw [strictUpperTri_mul_apply] at h02
    simp at h02

/-- The $\mathbb{Q}$-linear automorphism of `PaperLib.LinearMap.strictUpperTriSubalgebra` fixing
entries $(0, 1)$ and $(1, 2)$ and scaling entry $(0, 2)$ by $1/2$. -/
def strictUpperTriRotaBaxterEquiv :
    strictUpperTriSubalgebra ≃ₗ[ℚ] strictUpperTriSubalgebra where
  toFun M := ⟨Matrix.of fun i j ↦ (if i = 0 ∧ j = 2 then (2 : ℚ)⁻¹ else 1) * M.val i j,
    fun i j hij ↦ by simp [M.property i j hij]⟩
  map_add' M N := by ext i j; simp [mul_add]
  map_smul' c M := by ext i j; simp [mul_left_comm]
  invFun M := ⟨Matrix.of fun i j ↦ (if i = 0 ∧ j = 2 then 2 else 1) * M.val i j,
    fun i j hij ↦ by simp [M.property i j hij]⟩
  left_inv M := by ext i j; simp only [Matrix.of_apply]; split_ifs <;> ring
  right_inv M := by ext i j; simp only [Matrix.of_apply]; split_ifs <;> ring

/-- Entrywise evaluation of `PaperLib.LinearMap.strictUpperTriRotaBaxterEquiv` on a strictly
upper-triangular $3 \times 3$ rational matrix. -/
@[simp, grind =]
lemma strictUpperTriRotaBaxterEquiv_apply_entry (M : strictUpperTriSubalgebra) (i j : Fin 3) :
    (strictUpperTriRotaBaxterEquiv M).val i j =
      (if i = 0 ∧ j = 2 then (2 : ℚ)⁻¹ else 1) * M.val i j :=
  by rfl

/-- Entrywise evaluation of the inverse
`(PaperLib.LinearMap.strictUpperTriRotaBaxterEquiv).symm` on a strictly upper-triangular
$3 \times 3$ rational matrix. -/
@[simp, grind =]
lemma strictUpperTriRotaBaxterEquiv_symm_apply_entry (M : strictUpperTriSubalgebra)
    (i j : Fin 3) :
    (strictUpperTriRotaBaxterEquiv.symm M).val i j =
      (if i = 0 ∧ j = 2 then 2 else 1) * M.val i j :=
  by rfl

/-- The linear automorphism `PaperLib.LinearMap.strictUpperTriRotaBaxterEquiv` on strictly
upper-triangular $3 \times 3$ matrices over $\mathbb{Q}$ is a Rota–Baxter operator of weight
$0$. -/
theorem isRotaBaxterOp_strictUpperTriRotaBaxterEquiv :
    IsRotaBaxterOp strictUpperTriRotaBaxterEquiv.toLinearMap (0 : ℚ) := by
  rw [LinearEquiv.isRotaBaxterOp_zero_iff_leibniz]
  intro u v
  ext i j
  rw [strictUpperTriRotaBaxterEquiv_symm_apply_entry, strictUpperTri_mul_apply,
    NonUnitalSubalgebra.coe_add, Matrix.add_apply,
    strictUpperTri_mul_apply, strictUpperTri_mul_apply]
  split_ifs with h
  · have h1 : (strictUpperTriRotaBaxterEquiv.symm v).val 1 2 = v.val 1 2 := by
      rw [strictUpperTriRotaBaxterEquiv_symm_apply_entry, ite_eq_right (by decide), one_mul]
    have h2 : (strictUpperTriRotaBaxterEquiv.symm u).val 0 1 = u.val 0 1 := by
      rw [strictUpperTriRotaBaxterEquiv_symm_apply_entry, ite_eq_right (by decide), one_mul]
    rw [h1, h2]
    ring
  · ring

/-- Nontrivial non-unital witness: there exists a nontrivial non-unital associative
$\mathbb{Q}$-algebra with nonzero multiplication admitting an invertible weight-$0$ Rota–Baxter
operator (demonstrating sharpness of unitality in
`PaperLib.LinearEquiv.not_isRotaBaxterOp_zero`). -/
theorem exists_nontrivial_linearEquiv_isRotaBaxterOp_zero :
    ∃ (A : Type) (_ : NonUnitalRing A) (_ : Module ℚ A) (e : A ≃ₗ[ℚ] A),
      Nontrivial A ∧ (∃ x y : A, x * y ≠ 0) ∧ IsRotaBaxterOp e.toLinearMap (0 : ℚ) :=
  ⟨strictUpperTriSubalgebra, inferInstance, inferInstance, strictUpperTriRotaBaxterEquiv,
    inferInstance, exists_mul_ne_zero_strictUpperTriSubalgebra,
    isRotaBaxterOp_strictUpperTriRotaBaxterEquiv⟩

end SeparationWitnesses

end LinearMap

end PaperLib
