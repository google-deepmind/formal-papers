module

public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CrossedProduct.TwoTorsion
public import TauCeti.Algebra.Quaternion.Basic

import PaperLib.Algebra.BrauerGroup.Relative
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation

/-!
# Anti-Automorphisms, Involutions of the First Kind, and Brauer Two-Torsion

This module develops the theory of algebra anti-automorphisms (`A ≃ₐ[R] Aᵐᵒᵖ`), involutions of the
first kind (`[StarRing A] [StarModule R A]` with trivial base star), their Skolem--Noether
classification modulo inner automorphisms over finite-dimensional central simple algebras, and the
Albert--Riehm--Scharlau characterization of the `2`-torsion subgroup `Br(K)[2]` of the Brauer
group:

1. **Anti-automorphisms and involutions of the first kind** (`AlgEquiv`):
   - Over any commutative semiring `R` and associative `R`-algebra `A`, every involution of the
     first kind (`[StarRing A] [StarModule R A]` with `R` carrying the trivial star) induces a
     canonical `R`-algebra anti-automorphism `AlgEquiv.ofStarAlg R A : A ≃ₐ[R] Aᵐᵒᵖ` sending
     `x ↦ MulOpposite.op (star x)` of order dividing `2`
     (`AlgEquiv.unop_ofStarAlg_unop_ofStarAlg`). Conversely, any involutive anti-automorphism
     `e : A ≃ₐ[R] Aᵐᵒᵖ` equips `A` with an `R`-linear star-ring structure
     (`AlgEquiv.starRingOfAntiAut`, `AlgEquiv.starModule_of_antiAut`,
     `AlgEquiv.exists_starRing_starModule_iff`).
   - Squaring an anti-automorphism yields an `R`-algebra automorphism
     `AlgEquiv.antiAutSq : A ≃ₐ[R] A` sending `x ↦ (e (e x).unop).unop`.
   - Canonical transport of anti-automorphisms to opposite algebras (`AlgEquiv.antiAutMulOpposite`),
     matrix algebras via conjugate transposition (`AlgEquiv.antiAutMatrix`), tensor products
     (`AlgEquiv.antiAutTensorProduct`), and scalar extensions (`AlgEquiv.antiAutBaseChange`).
2. **Skolem--Noether classification of anti-automorphisms** (`AlgEquiv`):
   - Twisting a reference anti-automorphism `e₀ : A ≃ₐ[R] Aᵐᵒᵖ` by conjugation with `u : Aˣ` defines
     `AlgEquiv.conjAntiAut e₀ u : A ≃ₐ[R] Aᵐᵒᵖ`. Over a field `K` and a finite-dimensional central
     simple `K`-algebra `A`, every `e : A ≃ₐ[K] Aᵐᵒᵖ` has the form `AlgEquiv.conjAntiAut e₀ u`
     (`AlgEquiv.exists_conjAntiAut_eq`), unique up to central scalars `Kˣ`
     (`AlgEquiv.conjAntiAut_eq_conjAntiAut_iff`,
     `AlgEquiv.conjAntiAut_eq_conjAntiAut_iff_exists_unit`).
   - For every `e : A ≃ₐ[K] Aᵐᵒᵖ`, `e.antiAutSq` is inner (`AlgEquiv.exists_unit_antiAutSq_eq`), and
     every unit `b : Aˣ` implementing `e.antiAutSq` satisfies `(e (e b).unop).unop = b`
     (`AlgEquiv.antiAutSq_unit_eq_self`) and `(e b).unop * b ∈ Kˣ · 1`
     (`AlgEquiv.exists_unit_mul_self_of_antiAutSq_eq`).
3. **Brauer two-torsion characterization and active witnesses** (`TauCeti.BrauerGroup`):
   - Equivalent characterizations of `[A] ∈ Br(K)[2]` via `A ≃ₐ[K] Aᵐᵒᵖ` and via anti-automorphisms
     of the unique central division `K`-algebra representative `D`
     (`mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite`,
     `mk_sq_eq_one_iff_nonempty_algEquiv_mulOpposite`,
     `mem_twoTorsion_mk_iff_forall_centralDivisionRing`,
     `mem_twoTorsion_mk_iff_exists_centralDivisionRing`, `tfae_mem_twoTorsion_mk`), together with
     `mem_twoTorsion_mk_of_starModule`.
   - Active positive witness on Hamilton's real quaternions `ℍ[ℝ]` (`realQuaternionAntiAut`,
     `mem_twoTorsion_mk_real_quaternion`, `mk_real_quaternion_ne_one`) and active negative witness
     over `ℚ` producing a finite-dimensional central division `ℚ`-algebra `D` of period, Schur
     index, and degree `3` admitting neither a `ℚ`-algebra anti-automorphism nor an involution of
     the first kind (`exists_rat_centralDivisionRing_orderOf_eq_three`).

## Main declarations

* `AlgEquiv.ofStarAlg`, `AlgEquiv.starRingOfAntiAut`, `AlgEquiv.starModule_of_antiAut`,
  `AlgEquiv.exists_starRing_starModule_iff`: canonical correspondence between involutions of the
  first kind and involutive anti-automorphisms.
* `AlgEquiv.antiAutSq`, `AlgEquiv.antiAutMulOpposite`, `AlgEquiv.antiAutMatrix`,
  `AlgEquiv.antiAutTensorProduct`, `AlgEquiv.antiAutBaseChange`: square of an anti-automorphism and
  functoriality under opposite, matrix, tensor-product, and base-change constructions.
* `AlgEquiv.conjAntiAut`, `AlgEquiv.exists_conjAntiAut_eq`,
  `AlgEquiv.conjAntiAut_eq_conjAntiAut_iff`, `AlgEquiv.conjAntiAut_eq_conjAntiAut_iff_exists_unit`,
  `AlgEquiv.conjAntiAut_eq_conjAntiAut_iff_exists_mul_unit`,
  `AlgEquiv.exists_unit_antiAutSq_eq`, `AlgEquiv.antiAutSq_unit_eq_self`,
  `AlgEquiv.exists_unit_mul_self_of_antiAutSq_eq`: Skolem--Noether classification of
  anti-automorphisms and inner square structure.
* `TauCeti.BrauerGroup.mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite`,
  `TauCeti.BrauerGroup.mk_sq_eq_one_iff_nonempty_algEquiv_mulOpposite`,
  `TauCeti.BrauerGroup.tfae_mem_twoTorsion_mk`,
  `TauCeti.BrauerGroup.mem_twoTorsion_mk_of_starModule`: characterization of `Br(K)[2]` by
  anti-automorphisms and involutions of the first kind.
* `TauCeti.BrauerGroup.realQuaternionAntiAut`,
  `TauCeti.BrauerGroup.mem_twoTorsion_mk_real_quaternion`,
  `TauCeti.BrauerGroup.mk_real_quaternion_ne_one`,
  `TauCeti.BrauerGroup.exists_rat_centralDivisionRing_orderOf_eq_three`: positive real quaternion
  and negative rational division-algebra witnesses.
-/

public section

open scoped TensorProduct

/-! ### Anti-automorphisms, involutions of the first kind, and canonical transports -/

namespace AlgEquiv

section FirstKind

attribute [local instance] starRingOfComm

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Canonical `R`-algebra anti-automorphism `A ≃ₐ[R] Aᵐᵒᵖ` induced by an `R`-linear involution of
the first kind (`[StarRing A]` and `[StarModule R A]` with `R` carrying the trivial star), sending
`x ↦ MulOpposite.op (star x)` with inverse `y ↦ star y.unop`. -/
def ofStarAlg [StarRing A] [StarModule R A] : A ≃ₐ[R] Aᵐᵒᵖ where
  __ := starRingEquiv
  toFun x := MulOpposite.op (star x)
  invFun y := star y.unop
  map_smul' r x := by
    rw [star_smul, star_id_of_comm, MulOpposite.op_smul]

/-- Evaluation of `AlgEquiv.ofStarAlg R A` at `x : A`. -/
@[simp, grind =]
theorem ofStarAlg_apply [StarRing A] [StarModule R A] (x : A) :
    ofStarAlg R A x = MulOpposite.op (star x) :=
  (rfl)

/-- Underlying value of `AlgEquiv.ofStarAlg R A x` after `MulOpposite.unop`. -/
@[grind =]
theorem unop_ofStarAlg_apply [StarRing A] [StarModule R A] (x : A) :
    (ofStarAlg R A x).unop = star x :=
  (rfl)

/-- Inverse evaluation of `AlgEquiv.ofStarAlg R A` at `y : Aᵐᵒᵖ`. -/
@[simp, grind =]
theorem ofStarAlg_symm_apply [StarRing A] [StarModule R A] (y : Aᵐᵒᵖ) :
    (ofStarAlg R A).symm y = star y.unop :=
  (rfl)

/-- Every `R`-algebra anti-automorphism induced by an involution of the first kind is involutive:
applying `AlgEquiv.ofStarAlg R A` twice returns the original element. -/
@[grind =]
theorem unop_ofStarAlg_unop_ofStarAlg [StarRing A] [StarModule R A] (x : A) :
    (ofStarAlg R A (ofStarAlg R A x).unop).unop = x :=
  star_star x

variable {R A}

/-- Equip an `R`-algebra `A` with a `StarRing` structure from an involutive `R`-algebra
anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` satisfying `∀ x, (e (e x).unop).unop = x`. -/
@[instance_reducible]
def starRingOfAntiAut (e : A ≃ₐ[R] Aᵐᵒᵖ) (h : ∀ x : A, (e (e x).unop).unop = x) :
    StarRing A where
  star x := (e x).unop
  star_involutive := h
  star_mul x y := by rw [map_mul, MulOpposite.unop_mul]
  star_add x y := by rw [map_add, MulOpposite.unop_add]

/-- Evaluation of `star` for `AlgEquiv.starRingOfAntiAut`. -/
theorem starRingOfAntiAut_star (e : A ≃ₐ[R] Aᵐᵒᵖ) (h : ∀ x : A, (e (e x).unop).unop = x)
    (x : A) :
    @Star.star A (starRingOfAntiAut e h).toStar x = (e x).unop :=
  (rfl)

/-- The `StarRing` structure constructed by `AlgEquiv.starRingOfAntiAut` from an involutive
`R`-algebra anti-automorphism is `R`-linear (`StarModule R A` for the trivial star on `R`). -/
theorem starModule_of_antiAut (e : A ≃ₐ[R] Aᵐᵒᵖ) (h : ∀ x : A, (e (e x).unop).unop = x) :
    let _ : StarRing A := starRingOfAntiAut e h
    StarModule R A := by
  let _ : StarRing A := starRingOfAntiAut e h
  exact ⟨fun r x ↦ by
    change (e (r • x)).unop = r • (e x).unop
    rw [map_smul, MulOpposite.unop_smul]⟩

variable (R A) in
/-- **Characterization of involutions of the first kind**: an associative `R`-algebra `A` carries an
`R`-linear star-ring structure (`StarRing A` and `StarModule R A` with trivial star on `R`) if and
only if `A` admits an involutive `R`-algebra anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` satisfying
`∀ x, (e (e x).unop).unop = x`. -/
theorem exists_starRing_starModule_iff :
    (∃ (hS : StarRing A), @StarModule R A _ hS.toStar _) ↔
      ∃ e : A ≃ₐ[R] Aᵐᵒᵖ, ∀ x : A, (e (e x).unop).unop = x := by
  refine ⟨fun ⟨hS, hM⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨starRingOfAntiAut e he, starModule_of_antiAut e he⟩⟩
  let _ : StarRing A := hS
  have _ : StarModule R A := hM
  exact ⟨ofStarAlg R A, unop_ofStarAlg_unop_ofStarAlg R A⟩

end FirstKind

section Transport

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The square of an `R`-algebra anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ`, bundled as an `R`-algebra
automorphism `A ≃ₐ[R] A` sending `x ↦ (e (e x).unop).unop`. -/
def antiAutSq (e : A ≃ₐ[R] Aᵐᵒᵖ) : A ≃ₐ[R] A :=
  e.trans ((AlgEquiv.op e).trans (AlgEquiv.opOp R A).symm)

/-- Definitional decomposition of `AlgEquiv.antiAutSq`. -/
theorem antiAutSq_def (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    e.antiAutSq = e.trans ((AlgEquiv.op e).trans (AlgEquiv.opOp R A).symm) :=
  (rfl)

/-- Evaluation of `AlgEquiv.antiAutSq` at `x : A`. -/
@[simp, grind =]
theorem antiAutSq_apply (e : A ≃ₐ[R] Aᵐᵒᵖ) (x : A) :
    e.antiAutSq x = (e (e x).unop).unop :=
  (rfl)

/-- Inverse evaluation of `AlgEquiv.antiAutSq` at `x : A`. -/
@[simp, grind =]
theorem antiAutSq_symm_apply (e : A ≃ₐ[R] Aᵐᵒᵖ) (x : A) :
    e.antiAutSq.symm x = e.symm (MulOpposite.op (e.symm (MulOpposite.op x))) :=
  (rfl)

/-- Transport an `R`-algebra anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` to the opposite algebra `Aᵐᵒᵖ`,
yielding `Aᵐᵒᵖ ≃ₐ[R] (Aᵐᵒᵖ)ᵐᵒᵖ`. -/
def antiAutMulOpposite (e : A ≃ₐ[R] Aᵐᵒᵖ) : Aᵐᵒᵖ ≃ₐ[R] (Aᵐᵒᵖ)ᵐᵒᵖ :=
  AlgEquiv.op e

/-- Definitional formula for `AlgEquiv.antiAutMulOpposite`. -/
theorem antiAutMulOpposite_def (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    e.antiAutMulOpposite = AlgEquiv.op e :=
  (rfl)

/-- Evaluation of `AlgEquiv.antiAutMulOpposite` at `x : Aᵐᵒᵖ`. -/
@[simp, grind =]
theorem antiAutMulOpposite_apply (e : A ≃ₐ[R] Aᵐᵒᵖ) (x : Aᵐᵒᵖ) :
    e.antiAutMulOpposite x = MulOpposite.op (e x.unop) :=
  (rfl)

/-- Inverse evaluation of `AlgEquiv.antiAutMulOpposite` at `y : (Aᵐᵒᵖ)ᵐᵒᵖ`. -/
@[simp, grind =]
theorem antiAutMulOpposite_symm_apply (e : A ≃ₐ[R] Aᵐᵒᵖ) (y : (Aᵐᵒᵖ)ᵐᵒᵖ) :
    e.antiAutMulOpposite.symm y = MulOpposite.op (e.symm y.unop) :=
  (rfl)

/-- Transport an `R`-algebra anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` to the `n × n` matrix algebra
`Matrix n n A` via entrywise application followed by matrix transposition (`AlgEquiv.mopMatrix`),
sending `M ↦ (i, j ↦ (e (M j i)).unop)ᵐᵒᵖ`. -/
def antiAutMatrix (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    Matrix n n A ≃ₐ[R] (Matrix n n A)ᵐᵒᵖ :=
  e.mapMatrix.trans AlgEquiv.mopMatrix

/-- Definitional decomposition of `AlgEquiv.antiAutMatrix` via `mapMatrix` and `mopMatrix`. -/
theorem antiAutMatrix_def (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    e.antiAutMatrix n = e.mapMatrix.trans AlgEquiv.mopMatrix :=
  (rfl)

/-- Evaluation of `AlgEquiv.antiAutMatrix` on a matrix `M`. -/
@[simp, grind =]
theorem antiAutMatrix_apply (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃ₐ[R] Aᵐᵒᵖ)
    (M : Matrix n n A) :
    e.antiAutMatrix n M = MulOpposite.op (Matrix.of fun i j ↦ (e (M j i)).unop) :=
  (rfl)

/-- Entrywise `(i, j)`-evaluation of `(e.antiAutMatrix n M).unop`. -/
@[grind =]
theorem unop_antiAutMatrix_apply (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃ₐ[R] Aᵐᵒᵖ)
    (M : Matrix n n A) (i j : n) :
    (e.antiAutMatrix n M).unop i j = (e (M j i)).unop :=
  (rfl)

/-- Entrywise inverse evaluation of `AlgEquiv.antiAutMatrix`. -/
@[simp, grind =]
theorem antiAutMatrix_symm_apply (n : Type*) [Fintype n] [DecidableEq n] (e : A ≃ₐ[R] Aᵐᵒᵖ)
    (M : (Matrix n n A)ᵐᵒᵖ) (i j : n) :
    (e.antiAutMatrix n).symm M i j = e.symm (MulOpposite.op (M.unop j i)) :=
  (rfl)

/-- Transport `R`-algebra anti-automorphisms `eA : A ≃ₐ[R] Aᵐᵒᵖ` and `eB : B ≃ₐ[R] Bᵐᵒᵖ` to the
tensor product `A ⊗[R] B`. -/
def antiAutTensorProduct (eA : A ≃ₐ[R] Aᵐᵒᵖ) (eB : B ≃ₐ[R] Bᵐᵒᵖ) :
    A ⊗[R] B ≃ₐ[R] (A ⊗[R] B)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr eA eB).trans (Algebra.TensorProduct.opAlgEquiv R R A B)

/-- Definitional decomposition of `AlgEquiv.antiAutTensorProduct`. -/
theorem antiAutTensorProduct_def (eA : A ≃ₐ[R] Aᵐᵒᵖ) (eB : B ≃ₐ[R] Bᵐᵒᵖ) :
    antiAutTensorProduct eA eB =
      (Algebra.TensorProduct.congr eA eB).trans (Algebra.TensorProduct.opAlgEquiv R R A B) :=
  (rfl)

/-- Evaluation of `AlgEquiv.antiAutTensorProduct` on a pure tensor `a ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem antiAutTensorProduct_tmul (eA : A ≃ₐ[R] Aᵐᵒᵖ) (eB : B ≃ₐ[R] Bᵐᵒᵖ) (a : A) (b : B) :
    antiAutTensorProduct eA eB (a ⊗ₜ[R] b) =
      MulOpposite.op ((eA a).unop ⊗ₜ[R] (eB b).unop) :=
  (rfl)

/-- Inverse evaluation of `AlgEquiv.antiAutTensorProduct` on `MulOpposite.op (a ⊗ₜ[R] b)`. -/
@[simp, grind =]
theorem antiAutTensorProduct_symm_tmul (eA : A ≃ₐ[R] Aᵐᵒᵖ) (eB : B ≃ₐ[R] Bᵐᵒᵖ) (a : A) (b : B) :
    (antiAutTensorProduct eA eB).symm (MulOpposite.op (a ⊗ₜ[R] b)) =
      eA.symm (MulOpposite.op a) ⊗ₜ[R] eB.symm (MulOpposite.op b) := by
  simp [antiAutTensorProduct_def]

/-- Transport an `R`-algebra anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` along scalar extension to a
commutative `R`-algebra `S`, yielding an `S`-algebra anti-automorphism
`S ⊗[R] A ≃ₐ[S] (S ⊗[R] A)ᵐᵒᵖ`. -/
def antiAutBaseChange (S : Type*) [CommSemiring S] [Algebra R S] (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    S ⊗[R] A ≃ₐ[S] (S ⊗[R] A)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans
    (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A)

/-- Definitional decomposition of `AlgEquiv.antiAutBaseChange`. -/
theorem antiAutBaseChange_def (S : Type*) [CommSemiring S] [Algebra R S] (e : A ≃ₐ[R] Aᵐᵒᵖ) :
    e.antiAutBaseChange S =
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans
        (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A) :=
  (rfl)

/-- Evaluation of `AlgEquiv.antiAutBaseChange` on a pure tensor `s ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem antiAutBaseChange_tmul (S : Type*) [CommSemiring S] [Algebra R S] (e : A ≃ₐ[R] Aᵐᵒᵖ)
    (s : S) (a : A) :
    e.antiAutBaseChange S (s ⊗ₜ[R] a) = MulOpposite.op (s ⊗ₜ[R] (e a).unop) := by
  simp [antiAutBaseChange_def]

/-- Inverse evaluation of `AlgEquiv.antiAutBaseChange` on `MulOpposite.op (s ⊗ₜ[R] a)`. -/
@[simp, grind =]
theorem antiAutBaseChange_symm_tmul (S : Type*) [CommSemiring S] [Algebra R S] (e : A ≃ₐ[R] Aᵐᵒᵖ)
    (s : S) (a : A) :
    (e.antiAutBaseChange S).symm (MulOpposite.op (s ⊗ₜ[R] a)) =
      s ⊗ₜ[R] e.symm (MulOpposite.op a) := by
  simp [antiAutBaseChange_def]

end Transport

/-! ### Skolem--Noether classification of anti-automorphisms -/

section ConjAntiAut

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Twist a reference `R`-algebra anti-automorphism `e₀ : A ≃ₐ[R] Aᵐᵒᵖ` by conjugation with a unit
`u : Aˣ`, sending `x ↦ MulOpposite.op (u * (e₀ x).unop * u⁻¹)`. -/
def conjAntiAut (e₀ : A ≃ₐ[R] Aᵐᵒᵖ) (u : Aˣ) : A ≃ₐ[R] Aᵐᵒᵖ where
  toFun x := MulOpposite.op ((u : A) * (e₀ x).unop * (↑u⁻¹ : A))
  invFun y := e₀.symm (MulOpposite.op ((↑u⁻¹ : A) * y.unop * (u : A)))
  left_inv x := by
    simp [mul_assoc]
  right_inv y := by
    apply MulOpposite.unop_injective
    simp [mul_assoc]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, map_mul, MulOpposite.unop_mul]
    calc (u : A) * ((e₀ y).unop * (e₀ x).unop) * (↑u⁻¹ : A)
        = (u : A) * (e₀ y).unop * ((↑u⁻¹ : A) * (u : A)) * (e₀ x).unop * (↑u⁻¹ : A) := by
          rw [u.inv_mul, mul_one]
          simp only [mul_assoc]
      _ = ((u : A) * (e₀ y).unop * (↑u⁻¹ : A)) * ((u : A) * (e₀ x).unop * (↑u⁻¹ : A)) := by
          simp only [mul_assoc]
  map_add' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, map_add, MulOpposite.unop_add, mul_add, add_mul]
  map_smul' r x := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_smul, map_smul, mul_smul_comm, smul_mul_assoc]

/-- Evaluation of `AlgEquiv.conjAntiAut` at `x : A`. -/
@[simp, grind =]
theorem conjAntiAut_apply (e₀ : A ≃ₐ[R] Aᵐᵒᵖ) (u : Aˣ) (x : A) :
    conjAntiAut e₀ u x = MulOpposite.op ((u : A) * (e₀ x).unop * (↑u⁻¹ : A)) :=
  (rfl)

/-- Underlying value of `AlgEquiv.conjAntiAut e₀ u x` after `MulOpposite.unop`. -/
@[grind =]
theorem unop_conjAntiAut_apply (e₀ : A ≃ₐ[R] Aᵐᵒᵖ) (u : Aˣ) (x : A) :
    (conjAntiAut e₀ u x).unop = (u : A) * (e₀ x).unop * (↑u⁻¹ : A) :=
  (rfl)

/-- Inverse evaluation of `AlgEquiv.conjAntiAut` at `y : Aᵐᵒᵖ`. -/
@[simp, grind =]
theorem conjAntiAut_symm_apply (e₀ : A ≃ₐ[R] Aᵐᵒᵖ) (u : Aˣ) (y : Aᵐᵒᵖ) :
    (conjAntiAut e₀ u).symm y = e₀.symm (MulOpposite.op ((↑u⁻¹ : A) * y.unop * (u : A))) :=
  (rfl)

/-- Any unit `b : Aˣ` implementing the square `(e (e x).unop).unop = b * x * b⁻¹` of an
anti-automorphism `e : A ≃ₐ[R] Aᵐᵒᵖ` is fixed by `(e (e ·).unop).unop`. -/
theorem antiAutSq_unit_eq_self (e : A ≃ₐ[R] Aᵐᵒᵖ) {b : Aˣ}
    (hb : ∀ x : A, (e (e x).unop).unop = (b : A) * x * (↑b⁻¹ : A)) :
    (e (e (b : A)).unop).unop = b := by
  rw [hb (b : A), mul_assoc, b.mul_inv, mul_one]

end ConjAntiAut

section CentralConjAntiAut

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Algebra.IsCentral K A]

/-- Over a central `K`-algebra `A`, two units `u, v : Aˣ` determine the same twisted
anti-automorphism `AlgEquiv.conjAntiAut e₀ u = AlgEquiv.conjAntiAut e₀ v` if and only if
`u⁻¹ * v` lies in the scalar image `Set.range (algebraMap K A)`. -/
theorem conjAntiAut_eq_conjAntiAut_iff (e₀ : A ≃ₐ[K] Aᵐᵒᵖ) (u v : Aˣ) :
    conjAntiAut e₀ u = conjAntiAut e₀ v ↔
      ((u⁻¹ * v : Aˣ) : A) ∈ Set.range (algebraMap K A) := by
  constructor
  · intro h
    have hcenter : ((u⁻¹ * v : Aˣ) : A) ∈ Subalgebra.center K A := by
      rw [Subalgebra.mem_center_iff]
      intro y
      have hy : (conjAntiAut e₀ u (e₀.symm (MulOpposite.op y))).unop =
          (conjAntiAut e₀ v (e₀.symm (MulOpposite.op y))).unop := by
        rw [h]
      simp only [unop_conjAntiAut_apply, apply_symm_apply, MulOpposite.unop_op] at hy
      calc y * ((u⁻¹ * v : Aˣ) : A)
          = (↑u⁻¹ : A) * ((u : A) * y * (↑u⁻¹ : A)) * (v : A) := by
            rw [Units.val_mul]
            simp only [mul_assoc, u.inv_mul_cancel_left]
        _ = (↑u⁻¹ : A) * ((v : A) * y * (↑v⁻¹ : A)) * (v : A) := by
            rw [hy]
        _ = ((u⁻¹ * v : Aˣ) : A) * y := by
            rw [Units.val_mul]
            simp only [mul_assoc, v.inv_mul, mul_one]
    exact Algebra.mem_bot.mp (Algebra.IsCentral.out hcenter)
  · rintro ⟨c, hc⟩
    ext x
    apply MulOpposite.unop_injective
    simp only [unop_conjAntiAut_apply]
    have hv : (v : A) = (u : A) * algebraMap K A c := by
      calc (v : A) = (u : A) * ((u⁻¹ * v : Aˣ) : A) := by simp
        _ = (u : A) * algebraMap K A c := by rw [← hc]
    have h1 : (u : A) * (e₀ x).unop * (↑u⁻¹ : A) * (v : A) =
        (v : A) * (e₀ x).unop := by
      calc (u : A) * (e₀ x).unop * (↑u⁻¹ : A) * (v : A)
          = (u : A) * (e₀ x).unop * ((u⁻¹ * v : Aˣ) : A) := by
            rw [Units.val_mul]
            simp only [mul_assoc]
        _ = (u : A) * ((e₀ x).unop * algebraMap K A c) := by
            rw [← hc, mul_assoc]
        _ = (u : A) * algebraMap K A c * (e₀ x).unop := by
            rw [← Algebra.commutes c (e₀ x).unop, mul_assoc]
        _ = (v : A) * (e₀ x).unop := by rw [← hv]
    calc (u : A) * (e₀ x).unop * (↑u⁻¹ : A)
        = (u : A) * (e₀ x).unop * (↑u⁻¹ : A) * ((v : A) * (↑v⁻¹ : A)) := by
          rw [v.mul_inv, mul_one]
      _ = (v : A) * (e₀ x).unop * (↑v⁻¹ : A) := by
          rw [← mul_assoc _ (v : A), h1]

end CentralConjAntiAut

section CentralFieldAntiAut

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [Nontrivial A]

/-- Unit-form uniqueness for `AlgEquiv.conjAntiAut` over a field `K`: for any nontrivial central
`K`-algebra `A`, `conjAntiAut e₀ u = conjAntiAut e₀ v` if and only if `v` differs from `u` by a
central unit `c : Kˣ`. -/
theorem conjAntiAut_eq_conjAntiAut_iff_exists_unit (e₀ : A ≃ₐ[K] Aᵐᵒᵖ) (u v : Aˣ) :
    conjAntiAut e₀ u = conjAntiAut e₀ v ↔
      ∃ c : Kˣ, v = Units.map (algebraMap K A : K →* A) c * u := by
  rw [conjAntiAut_eq_conjAntiAut_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (u⁻¹ * v).ne_zero hc.symm
    refine ⟨Units.mk0 c hc_ne, Units.ext ?_⟩
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0]
    rw [Algebra.commutes c (u : A), hc]
    simp
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
    rw [← mul_assoc, ← Algebra.commutes (c : K) (↑u⁻¹ : A), mul_assoc, u.inv_mul, mul_one]

/-- Right-multiplied unit-form uniqueness for `AlgEquiv.conjAntiAut` over a field `K`:
`conjAntiAut e₀ u = conjAntiAut e₀ v` if and only if `v = u * algebraMap K A c` for some
`c : Kˣ`. -/
theorem conjAntiAut_eq_conjAntiAut_iff_exists_mul_unit (e₀ : A ≃ₐ[K] Aᵐᵒᵖ) (u v : Aˣ) :
    conjAntiAut e₀ u = conjAntiAut e₀ v ↔
      ∃ c : Kˣ, v = u * Units.map (algebraMap K A : K →* A) c := by
  rw [conjAntiAut_eq_conjAntiAut_iff_exists_unit]
  refine exists_congr fun c ↦ ?_
  have hcomm : Units.map (algebraMap K A : K →* A) c * u =
      u * Units.map (algebraMap K A : K →* A) c := by
    ext
    exact Algebra.commutes (c : K) (u : A)
  rw [hcomm]

/-- Over a field `K` and a nontrivial central `K`-algebra `A`, if a unit `b : Aˣ` implements the
square `(e (e x).unop).unop = b * x * b⁻¹` of `e : A ≃ₐ[K] Aᵐᵒᵖ`, then `(e b).unop * b` lies in
`Kˣ · 1`. -/
theorem exists_unit_mul_self_of_antiAutSq_eq (e : A ≃ₐ[K] Aᵐᵒᵖ) {b : Aˣ}
    (hb : ∀ x : A, (e (e x).unop).unop = (b : A) * x * (↑b⁻¹ : A)) :
    ∃ c : Kˣ, (e (b : A)).unop * (b : A) = algebraMap K A (c : K) := by
  let eb : Aˣ :=
    { val := (e (b : A)).unop
      inv := (e (↑b⁻¹ : A)).unop
      val_inv := by
        rw [← MulOpposite.unop_mul, ← map_mul, b.inv_mul, map_one, MulOpposite.unop_one]
      inv_val := by
        rw [← MulOpposite.unop_mul, ← map_mul, b.mul_inv, map_one, MulOpposite.unop_one] }
  have heb_val : (eb : A) = (e (b : A)).unop := rfl
  have heb_inv : (↑eb⁻¹ : A) = (e (↑b⁻¹ : A)).unop := rfl
  have hcenter : ((eb * b : Aˣ) : A) ∈ Subalgebra.center K A := by
    rw [Subalgebra.mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ : ∃ x : A, (e x).unop = y :=
      ⟨e.symm (MulOpposite.op y), by simp⟩
    have h1 : (b : A) * (e x).unop * (↑b⁻¹ : A) = (↑eb⁻¹ : A) * (e x).unop * (eb : A) := by
      calc (b : A) * (e x).unop * (↑b⁻¹ : A)
          = (e (e (e x).unop).unop).unop := (hb (e x).unop).symm
        _ = (e ((b : A) * x * (↑b⁻¹ : A))).unop := by rw [hb x]
        _ = (↑eb⁻¹ : A) * (e x).unop * (eb : A) := by
          simp only [map_mul, MulOpposite.unop_mul, heb_val, heb_inv, mul_assoc]
    calc (e x).unop * ((eb * b : Aˣ) : A)
        = (eb : A) * ((↑eb⁻¹ : A) * (e x).unop * (eb : A)) * (b : A) := by
          rw [Units.val_mul]
          simp only [mul_assoc, eb.mul_inv_cancel_left]
      _ = (eb : A) * ((b : A) * (e x).unop * (↑b⁻¹ : A)) * (b : A) := by rw [← h1]
      _ = ((eb * b : Aˣ) : A) * (e x).unop := by
          rw [Units.val_mul]
          simp only [mul_assoc, b.inv_mul, mul_one]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hcenter)
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact (eb * b).ne_zero hc.symm
  exact ⟨Units.mk0 c hc_ne, hc.symm⟩

end CentralFieldAntiAut

section SkolemNoetherCSA

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- **Skolem--Noether classification of anti-automorphisms**: given a reference `K`-algebra
anti-automorphism `e₀ : A ≃ₐ[K] Aᵐᵒᵖ` of a finite-dimensional central simple `K`-algebra `A`,
every `K`-algebra anti-automorphism `e : A ≃ₐ[K] Aᵐᵒᵖ` equals `AlgEquiv.conjAntiAut e₀ u` for some
unit `u : Aˣ`. -/
theorem exists_conjAntiAut_eq (e₀ e : A ≃ₐ[K] Aᵐᵒᵖ) :
    ∃ u : Aˣ, e = conjAntiAut e₀ u := by
  let ψ : A ≃ₐ[K] A :=
    (AlgEquiv.opOp K A).trans (e₀.symm.op.trans ((AlgEquiv.op e).trans (AlgEquiv.opOp K A).symm))
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K ψ
  refine ⟨u, AlgEquiv.ext fun x ↦ MulOpposite.unop_injective ?_⟩
  have hx := hu (e₀ x).unop
  simpa [ψ] using hx

/-- **Inner square of an anti-automorphism**: for any `K`-algebra anti-automorphism
`e : A ≃ₐ[K] Aᵐᵒᵖ` of a finite-dimensional central simple `K`-algebra `A`, its square is inner:
there exists `b : Aˣ` such that `(e (e x).unop).unop = b * x * b⁻¹` for all `x : A`. -/
theorem exists_unit_antiAutSq_eq (e : A ≃ₐ[K] Aᵐᵒᵖ) :
    ∃ b : Aˣ, ∀ x : A, (e (e x).unop).unop = (b : A) * x * (↑b⁻¹ : A) :=
  TauCeti.exists_unit_conj_of_algEquiv K e.antiAutSq

end SkolemNoetherCSA

end AlgEquiv

/-! ### Brauer two-torsion characterization by anti-automorphisms and witnesses -/

namespace TauCeti.BrauerGroup

universe u

section TwoTorsion

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- **Two-torsion characterization by anti-automorphisms**: for a finite-dimensional central simple
`K`-algebra `A` in the universe of `K`, `[A] ∈ Br(K)[2]` if and only if `A` admits a `K`-algebra
anti-automorphism `A ≃ₐ[K] Aᵐᵒᵖ`. -/
theorem mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite :
    mk (CSA.of K A) ∈ twoTorsion K ↔ Nonempty (A ≃ₐ[K] Aᵐᵒᵖ) := by
  rw [mem_twoTorsion, sq, ← inv_eq_iff_mul_eq_one, ← mk_op]
  constructor
  · intro h
    obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eA⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    have hDA : mk (CSA.of K A) = mk (CSA.of K D) := by
      calc mk (CSA.of K A) = mk (CSA.matrix (CSA.of K D) n) := mk_eq_mk_of_algEquiv eA
        _ = mk (CSA.of K D) := mk_matrix (CSA.of K D) n
    have hDop : mk (CSA.of K D) = mk (CSA.of K Dᵐᵒᵖ) := by
      calc mk (CSA.of K D) = mk (CSA.of K A) := hDA.symm
        _ = (mk (CSA.of K A))⁻¹ := h.symm
        _ = (mk (CSA.of K D))⁻¹ := by rw [hDA]
        _ = mk (CSA.of K Dᵐᵒᵖ) := (mk_op (CSA.of K D)).symm
    obtain ⟨eD⟩ := nonempty_algEquiv_of_mk_eq_mk hDop
    exact ⟨eA.trans ((eD.antiAutMatrix (Fin n)).trans (AlgEquiv.op eA.symm))⟩
  · rintro ⟨e⟩
    exact (mk_op (CSA.of K A)).trans (mk_eq_mk_of_algEquiv e.symm)

/-- Squaring form of `mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite`:
`mk (CSA.of K A) ^ 2 = 1` in `BrauerGroup K` if and only if `Nonempty (A ≃ₐ[K] Aᵐᵒᵖ)`. -/
theorem mk_sq_eq_one_iff_nonempty_algEquiv_mulOpposite :
    mk (CSA.of K A) ^ 2 = 1 ↔ Nonempty (A ≃ₐ[K] Aᵐᵒᵖ) := by
  rw [← mem_twoTorsion, mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite]

/-- Universal central-division-representative form of the `2`-torsion characterization:
`mk (CSA.of K A) ∈ twoTorsion K` if and only if every central division `K`-algebra `D` Brauer
equivalent to `A` admits a `K`-algebra anti-automorphism `D ≃ₐ[K] Dᵐᵒᵖ`. -/
theorem mem_twoTorsion_mk_iff_forall_centralDivisionRing :
    mk (CSA.of K A) ∈ twoTorsion K ↔
      ∀ (D : Type u) [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
        [FiniteDimensional K D],
        mk (CSA.of K A) = mk (CSA.of K D) → Nonempty (D ≃ₐ[K] Dᵐᵒᵖ) := by
  constructor
  · intro h D _ _ _ _ hAD
    rw [hAD] at h
    exact (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K D).mp h
  · intro h
    obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hAD⟩ :=
      exists_eq_mk_centralDivisionRing K (mk (CSA.of K A))
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    rw [hAD]
    exact (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K D).mpr (h D hAD)

/-- Existential central-division-representative form of the `2`-torsion characterization:
`mk (CSA.of K A) ∈ twoTorsion K` if and only if there exists a central division `K`-algebra `D`
representing `mk (CSA.of K A)` that admits a `K`-algebra anti-automorphism `D ≃ₐ[K] Dᵐᵒᵖ`. -/
theorem mem_twoTorsion_mk_iff_exists_centralDivisionRing :
    mk (CSA.of K A) ∈ twoTorsion K ↔
      ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
        (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D),
        mk (CSA.of K A) = mk (CSA.of K D) ∧ Nonempty (D ≃ₐ[K] Dᵐᵒᵖ) := by
  constructor
  · intro h
    obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hAD⟩ :=
      exists_eq_mk_centralDivisionRing K (mk (CSA.of K A))
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    have hD2 : mk (CSA.of K D) ∈ twoTorsion K := hAD ▸ h
    exact ⟨D, hDdiv, hDalg, hDcent, hDfin, hAD,
      (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K D).mp hD2⟩
  · rintro ⟨D, hDdiv, hDalg, hDcent, hDfin, hAD, hDop⟩
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    rw [hAD]
    exact (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K D).mpr hDop

/-- **TFAE characterization of Brauer two-torsion by anti-automorphisms**: for any
finite-dimensional central simple `K`-algebra `A` in the universe of `K`, the following are
equivalent:
1. `mk (CSA.of K A) ∈ twoTorsion K`;
2. `mk (CSA.of K A) ^ 2 = 1`;
3. `A` admits a `K`-algebra anti-automorphism `A ≃ₐ[K] Aᵐᵒᵖ`;
4. every central division `K`-algebra `D` Brauer equivalent to `A` admits `D ≃ₐ[K] Dᵐᵒᵖ`;
5. some central division `K`-algebra `D` Brauer equivalent to `A` admits `D ≃ₐ[K] Dᵐᵒᵖ`. -/
theorem tfae_mem_twoTorsion_mk :
    List.TFAE
      [mk (CSA.of K A) ∈ twoTorsion K,
       mk (CSA.of K A) ^ 2 = 1,
       Nonempty (A ≃ₐ[K] Aᵐᵒᵖ),
       ∀ (D : Type u) [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
         [FiniteDimensional K D],
         mk (CSA.of K A) = mk (CSA.of K D) → Nonempty (D ≃ₐ[K] Dᵐᵒᵖ),
       ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
         (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D),
         mk (CSA.of K A) = mk (CSA.of K D) ∧ Nonempty (D ≃ₐ[K] Dᵐᵒᵖ)] := by
  tfae_have 1 ↔ 2 := mem_twoTorsion
  tfae_have 1 ↔ 3 := mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K A
  tfae_have 1 ↔ 4 := mem_twoTorsion_mk_iff_forall_centralDivisionRing K A
  tfae_have 1 ↔ 5 := mem_twoTorsion_mk_iff_exists_centralDivisionRing K A
  tfae_finish

section StarFirstKind

attribute [local instance] starRingOfComm

/-- Every finite-dimensional central simple `K`-algebra `A` carrying an involution of the first
kind (`[StarRing A]` and `[StarModule K A]` with trivial star on `K`) represents a `2`-torsion
Brauer class `mk (CSA.of K A) ∈ twoTorsion K`. -/
theorem mem_twoTorsion_mk_of_starModule [StarRing A] [StarModule K A] :
    mk (CSA.of K A) ∈ twoTorsion K :=
  (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K A).mpr ⟨AlgEquiv.ofStarAlg K A⟩

end StarFirstKind

end TwoTorsion

section Witnesses

open Module
open scoped _root_.Quaternion _root_.NumberField IsMulCommutative

/-- **Explicit positive anti-automorphism witness over `ℝ`**: Hamilton's real quaternion algebra
`ℍ[ℝ]` carries standard quaternion conjugation as an involution of the first kind, inducing the
explicit `ℝ`-algebra anti-automorphism `AlgEquiv.ofStarAlg ℝ ℍ[ℝ] : ℍ[ℝ] ≃ₐ[ℝ] (ℍ[ℝ])ᵐᵒᵖ`. -/
def realQuaternionAntiAut : ℍ[ℝ] ≃ₐ[ℝ] (ℍ[ℝ])ᵐᵒᵖ :=
  AlgEquiv.ofStarAlg ℝ ℍ[ℝ]

/-- Definitional formula for `TauCeti.BrauerGroup.realQuaternionAntiAut`. -/
theorem realQuaternionAntiAut_def :
    realQuaternionAntiAut = AlgEquiv.ofStarAlg ℝ ℍ[ℝ] :=
  (rfl)

/-- Evaluation of `TauCeti.BrauerGroup.realQuaternionAntiAut` at `q : ℍ[ℝ]`. -/
@[grind =]
theorem realQuaternionAntiAut_apply (q : ℍ[ℝ]) :
    realQuaternionAntiAut q = MulOpposite.op (star q) :=
  (rfl)

/-- Inverse evaluation of `TauCeti.BrauerGroup.realQuaternionAntiAut` at `q : (ℍ[ℝ])ᵐᵒᵖ`. -/
@[grind =]
theorem realQuaternionAntiAut_symm_apply (q : (ℍ[ℝ])ᵐᵒᵖ) :
    realQuaternionAntiAut.symm q = star q.unop :=
  (rfl)

/-- **Active positive two-torsion witness over `ℝ`**: the Brauer class of `ℍ[ℝ]` belongs to
`twoTorsion ℝ`. -/
theorem mem_twoTorsion_mk_real_quaternion :
    mk (CSA.of ℝ ℍ[ℝ]) ∈ twoTorsion ℝ :=
  mem_twoTorsion_mk_of_starModule ℝ ℍ[ℝ]

/-- **Nontriviality of the real quaternion two-torsion witness**: `mk (CSA.of ℝ ℍ[ℝ]) ≠ 1` in
`BrauerGroup ℝ` (in fact `orderOf (mk (CSA.of ℝ ℍ[ℝ])) = 2`). -/
theorem mk_real_quaternion_ne_one :
    mk (CSA.of ℝ ℍ[ℝ]) ≠ 1 :=
  TauCeti.Quaternion.mk_ne_one

private lemma neg_one_ne_one_zmod_seven : (-1 : ZMod 7) ≠ 1 := by decide

private lemma two_sq_ne_one_zmod_seven : ((2 : ZMod 7) ^ 2) ≠ 1 := by decide

private theorem exists_cyclic_cubic_non_norm_rat :
    ∃ (L : Type) (_ : Field L) (_ : _root_.Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (g : Gal(L/ℚ)) (a : ℚˣ),
      finrank ℚ L = 3 ∧ (∀ σ : Gal(L/ℚ), σ ∈ Subgroup.zpowers g) ∧
      a ∉ TauCeti.normGroup ℚ L := by
  have h7 : Nat.Prime 7 := by decide
  have h2 : Nat.Prime 2 := by decide
  have : Fact (Nat.Prime 7) := ⟨h7⟩
  have : Fact (Nat.Prime 2) := ⟨h2⟩
  have : NeZero 7 := ⟨by decide⟩
  let F := CyclotomicField 7 ℚ
  let _ : IsCyclotomicExtension {7} ℚ F := CyclotomicField.isCyclotomicExtension 7 ℚ
  have : NumberField F := IsCyclotomicExtension.numberField {7} ℚ F
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {7} ℚ F
  let eZ : Gal(F/ℚ) ≃* (ZMod 7)ˣ := IsCyclotomicExtension.Rat.galEquivZMod 7 F
  have : IsMulCommutative Gal(F/ℚ) :=
    ⟨⟨fun x y ↦ eZ.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  let u6 : (ZMod 7)ˣ := -1
  let N : Subgroup Gal(F/ℚ) := Subgroup.zpowers (eZ.symm u6)
  have hN : N.Normal := Subgroup.normal_of_isMulCommutative N
  let L := IntermediateField.fixedField N
  have : NumberField L := NumberField.of_tower ℚ F L
  have : IsGalois ℚ L := @IsGalois.of_fixedField_normal_subgroup ℚ F _ _ _ _ N hN
  have hcardF : Nat.card Gal(F/ℚ) = 6 := by
    rw [Nat.card_congr eZ.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime h7]
  have hu6_sq : u6 ^ 2 = 1 := neg_one_sq
  have hu6_ne : u6 ≠ 1 := fun h ↦
    neg_one_ne_one_zmod_seven (by simpa [u6] using congrArg Units.val h)
  have hu6_ord : _root_.orderOf u6 = 2 := orderOf_eq_prime hu6_sq hu6_ne
  have hsymm_ord : _root_.orderOf (eZ.symm u6) = 2 :=
    (MulEquiv.orderOf_eq eZ.symm u6).trans hu6_ord
  have hcardN : Nat.card N = 2 := (Nat.card_zpowers (eZ.symm u6)).trans hsymm_ord
  let eQ : (Gal(F/ℚ) ⧸ N) ≃* Gal(L/ℚ) := @IsGalois.normalAutEquivQuotient ℚ F _ _ _ _ _ N hN
  have hcardL : Nat.card Gal(L/ℚ) = 3 := by
    have hmul := Subgroup.card_mul_index N
    rw [hcardN, hcardF, Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv] at hmul
    omega
  have hdegL : finrank ℚ L = 3 := (IsGalois.card_aut_eq_finrank ℚ L).symm.trans hcardL
  have _ : IsCyclic Gal(L/ℚ) := isCyclic_of_prime_card hcardL
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Gal(L/ℚ))
  have hg_all : ∀ σ : Gal(L/ℚ), σ ∈ Subgroup.zpowers g := by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g).trans hg)
    intro σ
    rw [htop]
    trivial
  let a : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have ha_not_norm : a ∉ TauCeti.normGroup ℚ L := by
    intro ha_mem
    obtain ⟨x, hx⟩ := TauCeti.mem_normGroup_iff.mp ha_mem
    have hfix := TauCeti.NumberField.galEquivZMod_symm_zpow_padicValRat_norm_mem_fixingSubgroup
      (n := 7) (F := F) (p := 2) (by decide) L (x : L)
    have hnorm2 : _root_.Algebra.norm ℚ (x : L) = (2 : ℚ) := hx
    have hval1 : padicValRat 2 (_root_.Algebra.norm ℚ (x : L)) = 1 := by
      rw [hnorm2]
      exact padicValRat.self one_lt_two
    rw [hval1, zpow_one] at hfix
    have hmem : eZ.symm (ZMod.unitOfCoprime 2 (by decide)) ∈ N := by
      rw [← IntermediateField.fixingSubgroup_fixedField (F := ℚ) (E := F) N]
      exact hfix
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk' : u6 ^ k = ZMod.unitOfCoprime 2 (by decide) := by
      apply eZ.symm.injective
      simpa [eZ] using hk
    have hsq2 : (u6 ^ k) ^ 2 = 1 := by
      rw [← zpow_ofNat, ← zpow_mul, mul_comm, zpow_mul, zpow_ofNat, hu6_sq, one_zpow]
    rw [hk'] at hsq2
    have hval4 : ((ZMod.unitOfCoprime 2 (by decide) ^ 2 : (ZMod 7)ˣ) : ZMod 7) = 1 :=
      congrArg Units.val hsq2
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hval4
    exact two_sq_ne_one_zmod_seven hval4
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, g, a, hdegL, hg_all,
    ha_not_norm⟩

private theorem exists_rat_centralDivisionRing_deg_three :
    ∃ (D : Type) (_ : DivisionRing D) (_ : _root_.Algebra ℚ D) (_ : _root_.Algebra.IsCentral ℚ D)
      (_ : FiniteDimensional ℚ D),
      _root_.orderOf (mk (CSA.of ℚ D)) = 3 ∧
      TauCeti.Algebra.index ℚ D = 3 ∧
      TauCeti.Algebra.deg ℚ D = 3 := by
  obtain ⟨L, hLf, hLa, hLfin, hLgal, g, a, hdegL, hg_all, ha_not_norm⟩ :=
    exists_cyclic_cubic_non_norm_rat
  let _ := hLf; let _ := hLa; let _ := hLfin; let _ := hLgal
  obtain ⟨c, hc⟩ := TauCeti.TwoCocycle.exists_cohomologyClass_eq
    (TauCeti.cyclicClass hg_all (Additive.ofMul a))
  have hc_ne_one : crossedProductClass c ≠ 1 := by
    intro hc1
    rw [crossedProductClass_eq_one_iff, TauCeti.TwoCocycle.cohomologous_iff_cohomologyClass_eq,
      hc, TauCeti.TwoCocycle.cohomologyClass_one, eq_comm, TauCeti.cyclicClass_eq_zero_iff] at hc1
    exact ha_not_norm hc1
  have hc_cube_one : crossedProductClass c ^ 3 = 1 := by
    have hpow_eq : crossedProductClass c ^ 3 = crossedProductClass (c ^ 3) := by
      rw [pow_succ, pow_two, ← crossedProductClass_mul, ← crossedProductClass_mul,
        ← pow_two, ← pow_succ]
    rw [hpow_eq, crossedProductClass_eq_one_iff,
      TauCeti.TwoCocycle.cohomologous_iff_cohomologyClass_eq]
    have hpow3 : (c ^ 3).cohomologyClass = 3 • c.cohomologyClass := by
      rw [pow_succ, pow_two, TauCeti.TwoCocycle.cohomologyClass_mul,
        TauCeti.TwoCocycle.cohomologyClass_mul]
      abel
    rw [TauCeti.TwoCocycle.cohomologyClass_one, hpow3, hc, ← map_nsmul, ← ofMul_pow, eq_comm,
      TauCeti.cyclicClass_eq_zero_iff, ← hdegL]
    exact TauCeti.pow_finrank_mem_normGroup (K := ℚ) (L := L) a
  have hord_c : _root_.orderOf (crossedProductClass c) = 3 :=
    orderOf_eq_prime hc_cube_one hc_ne_one
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hDc⟩ :=
    exists_eq_mk_centralDivisionRing ℚ (crossedProductClass c)
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  have hordD : _root_.orderOf (mk (CSA.of ℚ D)) = 3 := hDc ▸ hord_c
  have hD_ne_one : mk (CSA.of ℚ D) ≠ 1 := hDc ▸ hc_ne_one
  have hdeg_c : TauCeti.Algebra.deg ℚ (CrossedProduct c) = 3 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq
      ((CrossedProduct.finrank_eq_finrank_sq c).trans (by rw [hdegL]))
  have hdvd3 : TauCeti.Algebra.deg ℚ D ∣ 3 := by
    have hidx_eq : TauCeti.Algebra.index ℚ (CrossedProduct c) = TauCeti.Algebra.deg ℚ D := by
      obtain ⟨n, m, hn, hm, ⟨eM⟩⟩ := mk_eq_mk_iff.mp (crossedProductClass_def c ▸ hDc)
      have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      calc TauCeti.Algebra.index ℚ (CrossedProduct c)
          = TauCeti.Algebra.index ℚ (Matrix (Fin n) (Fin n) (CrossedProduct c)) :=
            (TauCeti.Algebra.index_matrix n).symm
        _ = TauCeti.Algebra.index ℚ (Matrix (Fin m) (Fin m) D) :=
            TauCeti.Algebra.index_eq_of_algEquiv eM
        _ = TauCeti.Algebra.deg ℚ D :=
            TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix AlgEquiv.refl
    rw [← hdeg_c, ← hidx_eq]
    exact TauCeti.Algebra.index_dvd_deg ℚ (CrossedProduct c)
  have hdegD_ne_one : TauCeti.Algebra.deg ℚ D ≠ 1 := by
    intro h1
    apply hD_ne_one
    rw [mk_eq_one_iff_isSplittingField, TauCeti.Algebra.isSplittingField_self_iff_index_eq_one,
      TauCeti.Algebra.index_eq_deg_of_divisionRing]
    exact h1
  have hdegD : TauCeti.Algebra.deg ℚ D = 3 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3).resolve_left hdegD_ne_one
  have hidxD : TauCeti.Algebra.index ℚ D = 3 :=
    (TauCeti.Algebra.index_eq_deg_of_divisionRing D).trans hdegD
  exact ⟨D, hDdiv, hDalg, hDcent, hDfin, hordD, hidxD, hdegD⟩

/-- **Active negative non-self-opposite division-algebra witness over `ℚ`**: there exists a
finite-dimensional central division `ℚ`-algebra `D` of period `orderOf (mk (CSA.of ℚ D)) = 3`,
Schur index `TauCeti.Algebra.index ℚ D = 3`, and degree `TauCeti.Algebra.deg ℚ D = 3` whose Brauer
class does not lie in `twoTorsion ℚ`, so `D` admits neither a `ℚ`-algebra anti-automorphism
`D ≃ₐ[ℚ] Dᵐᵒᵖ` nor a `ℚ`-linear involution of the first kind. -/
theorem exists_rat_centralDivisionRing_orderOf_eq_three :
    ∃ (D : Type) (_ : DivisionRing D) (_ : _root_.Algebra ℚ D) (_ : _root_.Algebra.IsCentral ℚ D)
      (_ : FiniteDimensional ℚ D),
      _root_.orderOf (mk (CSA.of ℚ D)) = 3 ∧
      TauCeti.Algebra.index ℚ D = 3 ∧
      TauCeti.Algebra.deg ℚ D = 3 ∧
      mk (CSA.of ℚ D) ∉ twoTorsion ℚ ∧
      ¬ Nonempty (D ≃ₐ[ℚ] Dᵐᵒᵖ) ∧
      ¬ ∃ (hS : StarRing D), @StarModule ℚ D _ hS.toStar _ := by
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hord3, hidx3, hdeg3⟩ :=
    exists_rat_centralDivisionRing_deg_three
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  have hnot_two : mk (CSA.of ℚ D) ∉ twoTorsion ℚ := by
    rw [mem_twoTorsion, ← orderOf_dvd_iff_pow_eq_one, hord3]
    decide
  have hnot_anti : ¬ Nonempty (D ≃ₐ[ℚ] Dᵐᵒᵖ) :=
    mt (mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite ℚ D).mpr hnot_two
  have hnot_star : ¬ ∃ (hS : StarRing D), @StarModule ℚ D _ hS.toStar _ := by
    rintro ⟨hS, hM⟩
    let _ : StarRing D := hS
    have _ : StarModule ℚ D := hM
    exact hnot_two (mem_twoTorsion_mk_of_starModule ℚ D)
  exact ⟨D, hDdiv, hDalg, hDcent, hDfin, hord3, hidx3, hdeg3, hnot_two, hnot_anti, hnot_star⟩

end Witnesses

end TauCeti.BrauerGroup
