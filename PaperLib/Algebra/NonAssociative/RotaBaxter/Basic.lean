module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie

/-!
# Associative and Lie Rota–Baxter Operators, Splittings, and Deformation Bimodules

This module defines associative and Lie Rota–Baxter operators of arbitrary weight `wt : R` over a
commutative ring `R`, constructs the Aguiar–Loday dendriform and double associative splittings
(`RotaBaxterDouble`), the deformation bimodule actions (`rbLeftAct`, `rbRightAct`), the Lie
Rota–Baxter splittings into post-Lie and left pre-Lie algebras (`LieRotaBaxterPostLie`,
`LieRotaBaxterPreLie`), and non-vacuity and separation witnesses (`fstProjEnd`,
`lowerToUpperMatrixEnd`).

## Main declarations

- `RotaBaxter.IsRotaBaxterOp`, `RotaBaxter.isRotaBaxterOp_def`, `RotaBaxter.isRotaBaxterOp_iff`,
  `RotaBaxter.isRotaBaxterOp_iff_isRotaBaxterOperator`: associative Rota–Baxter operator predicate
  of weight `wt`, factored onto the canonical `IsRotaBaxterOperator` predicate.
- `RotaBaxter.IsLieRotaBaxterOp`, `RotaBaxter.isLieRotaBaxterOp_def`,
  `RotaBaxter.isLieRotaBaxterOp_iff`: Lie Rota–Baxter operator predicate of weight `wt`.
- `RotaBaxter.RotaBaxterDouble`, `RotaBaxter.RotaBaxterDouble.toTargetHom`,
  `RotaBaxter.RotaBaxterDouble.doubleEnd`: double associative product, induced dendriform algebra,
  and target algebra homomorphism.
- `RotaBaxter.rbLeftAct`, `RotaBaxter.rbRightAct`, `RotaBaxter.rbLeftAct_double`,
  `RotaBaxter.rbRightAct_double`, `RotaBaxter.rbLeftAct_rbRightAct_comm`: Rota–Baxter deformation
  bimodule over the double associative product.
- `RotaBaxter.LieRotaBaxterPostLie`, `RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom`,
  `RotaBaxter.LieRotaBaxterPreLie`: Lie Rota–Baxter splittings into post-Lie and left pre-Lie
  algebras.
- `RotaBaxter.fstProjEnd`, `RotaBaxter.lowerToUpperMatrixEnd`,
  `RotaBaxter.exists_nontrivial_isRotaBaxterOp_zero`, `RotaBaxter.not_isRotaBaxterOp_zero_id`,
  `RotaBaxter.exists_nontrivial_isLieRotaBaxterOp_zero`,
  `RotaBaxter.not_isLieRotaBaxterOp_zero_id`: non-vacuity and separation witnesses.

## References

* Jun Jiang, Yunhe Sheng, *Representations and cohomologies of relative Rota-Baxter Lie algebras
  and applications*, arXiv:2108.08294 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace RotaBaxter

section Predicates

/-- An `R`-linear endomorphism `P` of a non-unital associative `R`-algebra `A` is a Rota–Baxter
operator of weight `wt : R` if `P x * P y = P (P x * y + x * P y + wt • (x * y))`. -/
class IsRotaBaxterOp {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (wt : R) (P : A →ₗ[R] A) : Prop where
  /-- The Rota–Baxter identity of weight `wt`, factored onto `IsRotaBaxterOperator`. -/
  map_mul_rotaBaxter : IsRotaBaxterOperator wt P

/-- Equivalence between `RotaBaxter.IsRotaBaxterOp` and the canonical `IsRotaBaxterOperator`
predicate. -/
theorem isRotaBaxterOp_iff_isRotaBaxterOperator {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] (wt : R) (P : A →ₗ[R] A) :
    IsRotaBaxterOp wt P ↔ IsRotaBaxterOperator wt P :=
  ⟨fun h ↦ h.map_mul_rotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Characterizing identity for `RotaBaxter.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (wt : R) (P : A →ₗ[R] A) :
    IsRotaBaxterOp wt P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + wt • (x * y)) :=
  (isRotaBaxterOp_iff_isRotaBaxterOperator wt P).trans (isRotaBaxterOperator_iff wt P)

/-- Simplification characterization of `RotaBaxter.IsRotaBaxterOp wt P`. -/
@[simp, grind =] theorem isRotaBaxterOp_iff {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] {wt : R} {P : A →ₗ[R] A} :
    IsRotaBaxterOp wt P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + wt • (x * y)) :=
  isRotaBaxterOp_def wt P

/-- An `R`-linear endomorphism `P` of a Lie `R`-algebra `L` is a Lie Rota–Baxter operator of weight
`wt : R` if `⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆)`. -/
class IsLieRotaBaxterOp {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (wt : R) (P : L →ₗ[R] L) : Prop where
  /-- The Lie Rota–Baxter identity of weight `wt`. -/
  map_lie_rotaBaxter (x y : L) : ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆)

/-- Characterizing identity for `RotaBaxter.IsLieRotaBaxterOp`. -/
theorem isLieRotaBaxterOp_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (wt : R) (P : L →ₗ[R] L) :
    IsLieRotaBaxterOp wt P ↔ ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆) :=
  ⟨fun h ↦ h.map_lie_rotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `RotaBaxter.IsLieRotaBaxterOp wt P`. -/
@[simp, grind =] theorem isLieRotaBaxterOp_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {wt : R} {P : L →ₗ[R] L} :
    IsLieRotaBaxterOp wt P ↔ ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆) :=
  isLieRotaBaxterOp_def wt P
end Predicates

/-- Type synonym equipping `A` with the Aguiar–Loday dendriform operations and double associative
product `x *_{wt} y = x * P y + P x * y + wt • (x * y)`, factored onto `RotaBaxter.Double`. -/
@[expose] def RotaBaxterDouble {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (wt : R) (P : A →ₗ[R] A) : Type _ :=
  RotaBaxter.Double wt P

namespace RotaBaxterDouble

/-- Canonical equivalence between `A` and `RotaBaxterDouble wt P`. -/
@[expose] def ofDouble {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (wt : R) (P : A →ₗ[R] A) : A ≃ RotaBaxterDouble wt P :=
  RotaBaxter.Double.ofDouble wt P

section Basic
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A] {wt : R} {P : A →ₗ[R] A}

/-- Additive group structure on `RotaBaxterDouble wt P` inherited from `RotaBaxter.Double`. -/
instance instAddCommGroup : AddCommGroup (RotaBaxterDouble wt P) :=
  inferInstanceAs (AddCommGroup (RotaBaxter.Double wt P))

/-- `R`-module structure on `RotaBaxterDouble wt P` inherited from `RotaBaxter.Double`. -/
instance instModule : Module R (RotaBaxterDouble wt P) :=
  inferInstanceAs (Module R (RotaBaxter.Double wt P))

/-- The double Rota–Baxter product `x *_{wt} y = x * P y + P x * y + wt • (x * y)`. -/
instance instMul : Mul (RotaBaxterDouble wt P) :=
  inferInstanceAs (Mul (RotaBaxter.Double wt P))

/-- The equivalence `(ofDouble wt P).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : (ofDouble wt P).symm 0 = 0 := rfl

/-- The equivalence `(ofDouble wt P).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (x + y) = (ofDouble wt P).symm x + (ofDouble wt P).symm y := rfl

/-- The equivalence `(ofDouble wt P).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (r • x) = r • (ofDouble wt P).symm x := rfl

/-- Formula for the double Rota–Baxter product under `(ofDouble wt P).symm`. -/
@[simp, grind =] theorem symm_mul (x y : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (x * y) = (ofDouble wt P).symm x * P ((ofDouble wt P).symm y) +
      P ((ofDouble wt P).symm x) * (ofDouble wt P).symm y +
      wt • ((ofDouble wt P).symm x * (ofDouble wt P).symm y) := by
  have h := RotaBaxter.Double.symm_mul (w := wt) (P := P) x y
  rw [add_comm (P _ * _)] at h
  exact h

/-- Distributive non-unital ring structure (prior to associativity) on `RotaBaxterDouble wt P`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (RotaBaxterDouble wt P) :=
  inferInstanceAs (NonUnitalNonAssocRing (RotaBaxter.Double wt P))

/-- The operator `P` transported to an `R`-linear endomorphism of `RotaBaxterDouble wt P`. -/
@[expose] def doubleEnd : RotaBaxterDouble wt P →ₗ[R] RotaBaxterDouble wt P :=
  RotaBaxter.Double.doubleEnd

/-- Evaluating `doubleEnd` under `(ofDouble wt P).symm` applies `P`. -/
@[simp, grind =] theorem symm_doubleEnd (x : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (doubleEnd (wt := wt) (P := P) x) = P ((ofDouble wt P).symm x) :=
  RotaBaxter.Double.symm_doubleEnd x

/-- Aguiar–Loday splitting: any associative Rota–Baxter operator `P` of weight `wt` induces a
`DendriformRing` structure on `RotaBaxterDouble wt P`. -/
instance instDendriformRing [hP : IsRotaBaxterOp wt P] [SMulCommClass R A A] [IsScalarTower R A A] :
    DendriformRing (RotaBaxterDouble wt P) where
  prec x y := ofDouble wt P ((ofDouble wt P).symm x * P ((ofDouble wt P).symm y) +
    wt • ((ofDouble wt P).symm x * (ofDouble wt P).symm y))
  succ x y := ofDouble wt P (P ((ofDouble wt P).symm x) * (ofDouble wt P).symm y)
  add_prec x y z := (ofDouble wt P).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, add_mul, smul_add]; abel
  prec_add x y z := (ofDouble wt P).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, map_add, mul_add, smul_add]; abel
  add_succ x y z := (ofDouble wt P).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, map_add, add_mul]
  succ_add x y z := (ofDouble wt P).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, mul_add]
  prec_prec x y z := (ofDouble wt P).symm.injective <| by
    let v := (ofDouble wt P).symm y; let w := (ofDouble wt P).symm z
    simp only [symm_add, Equiv.symm_apply_apply]
    have hrw : P (v * P w + wt • (v * w) + P v * w) = P v * P w := by
      rw [hP.map_mul_rotaBaxter]; congr 1; abel
    rw [hrw]; simp only [add_mul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add]; abel
  succ_prec x y z := (ofDouble wt P).symm.injective <| by
    simp only [Equiv.symm_apply_apply, mul_add, mul_assoc, mul_smul_comm]
  add_succ_eq_succ_succ x y z := (ofDouble wt P).symm.injective <| by
    let u := (ofDouble wt P).symm x; let v := (ofDouble wt P).symm y
    simp only [symm_add, Equiv.symm_apply_apply]
    have hrw : P (u * P v + wt • (u * v) + P u * v) = P u * P v := by
      rw [hP.map_mul_rotaBaxter]; congr 1; abel
    rw [hrw, mul_assoc]

/-- The double Rota–Baxter product `x *_{wt} y` is associative on `RotaBaxterDouble wt P`. -/
instance instNonUnitalRing [hP : IsRotaBaxterOp wt P] [SMulCommClass R A A] [IsScalarTower R A A] :
    NonUnitalRing (RotaBaxterDouble wt P) where
  __ := (inferInstance : NonUnitalNonAssocRing (RotaBaxterDouble wt P))
  mul_assoc x y z := (ofDouble wt P).symm.injective <| by
    have ha : (ofDouble wt P).symm (x * y * z) =
        RotaBaxter.doubleMul wt P
          (RotaBaxter.doubleMul wt P ((ofDouble wt P).symm x) ((ofDouble wt P).symm y))
          ((ofDouble wt P).symm z) := by
      simp only [symm_mul, RotaBaxter.doubleMul_apply]
      rw [add_comm ((ofDouble wt P).symm x * P ((ofDouble wt P).symm y)),
        add_comm ((P _ * _ + _ + _) * P _)]
    have hb : (ofDouble wt P).symm (x * (y * z)) =
        RotaBaxter.doubleMul wt P ((ofDouble wt P).symm x)
          (RotaBaxter.doubleMul wt P ((ofDouble wt P).symm y) ((ofDouble wt P).symm z)) := by
      simp only [symm_mul, RotaBaxter.doubleMul_apply]
      rw [add_comm ((ofDouble wt P).symm y * P ((ofDouble wt P).symm z)),
        add_comm ((ofDouble wt P).symm x * P _)]
    rw [ha, hb]
    exact hP.map_mul_rotaBaxter.doubleMul_assoc _ _ _

/-- A Rota–Baxter operator `P` of weight `wt` is a non-unital `R`-algebra homomorphism from
`RotaBaxterDouble wt P` into `A`. -/
@[expose] def toTargetHom [hP : IsRotaBaxterOp wt P] : RotaBaxterDouble wt P →ₙₐ[R] A :=
  RotaBaxter.Double.toTargetHom hP.map_mul_rotaBaxter

/-- Applying `toTargetHom` to `x` evaluates `P ((ofDouble wt P).symm x)`. -/
@[simp, grind =] theorem toTargetHom_apply [hP : IsRotaBaxterOp wt P] (x : RotaBaxterDouble wt P) :
    (toTargetHom (wt := wt) (P := P) x : A) = P ((ofDouble wt P).symm x) :=
  RotaBaxter.Double.toTargetHom_apply hP.map_mul_rotaBaxter x
end Basic

section Algebra
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] {wt : R} {P : A →ₗ[R] A}

/-- Left scalar-multiplication compatibility for `RotaBaxterDouble wt P`. -/
instance instIsScalarTower : IsScalarTower R (RotaBaxterDouble wt P) (RotaBaxterDouble wt P) :=
  inferInstanceAs (IsScalarTower R (RotaBaxter.Double wt P) (RotaBaxter.Double wt P))

/-- Right scalar-multiplication compatibility for `RotaBaxterDouble wt P`. -/
instance instSMulCommClass : SMulCommClass R (RotaBaxterDouble wt P) (RotaBaxterDouble wt P) :=
  inferInstanceAs (SMulCommClass R (RotaBaxter.Double wt P) (RotaBaxter.Double wt P))

/-- Formula for the left dendriform product `DendriformRing.prec` on `RotaBaxterDouble wt P`. -/
@[simp, grind =] theorem symm_prec [IsRotaBaxterOp wt P] (x y : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (DendriformRing.prec x y) =
      (ofDouble wt P).symm x * P ((ofDouble wt P).symm y) +
        wt • ((ofDouble wt P).symm x * (ofDouble wt P).symm y) := rfl

/-- Formula for the right dendriform product `DendriformRing.succ` on `RotaBaxterDouble wt P`. -/
@[simp, grind =] theorem symm_succ [IsRotaBaxterOp wt P] (x y : RotaBaxterDouble wt P) :
    (ofDouble wt P).symm (DendriformRing.succ x y) =
      P ((ofDouble wt P).symm x) * (ofDouble wt P).symm y := rfl

/-- Every associative Rota–Baxter operator `P` of weight `wt` makes `RotaBaxterDouble wt P` a
`DendriformModule R`. -/
instance instDendriformModule [IsRotaBaxterOp wt P] :
    DendriformModule R (RotaBaxterDouble wt P) where
  smul_prec r x y := (ofDouble wt P).symm.injective <| by
    simp only [symm_prec, symm_smul, smul_mul_assoc, smul_add, smul_comm wt r]
  prec_smul r x y := (ofDouble wt P).symm.injective <| by
    simp only [symm_prec, symm_smul, map_smul, mul_smul_comm, smul_add, smul_comm wt r]
  smul_succ r x y := (ofDouble wt P).symm.injective <| by
    simp only [symm_succ, symm_smul, map_smul, smul_mul_assoc]
  succ_smul r x y := (ofDouble wt P).symm.injective <| by
    simp only [symm_succ, symm_smul, mul_smul_comm]

/-- A Rota–Baxter operator `P` of weight `wt` on `A` remains a Rota–Baxter operator of weight `wt`
on `RotaBaxterDouble wt P`. -/
instance instIsRotaBaxterOpDoubleEnd [hP : IsRotaBaxterOp wt P] :
    IsRotaBaxterOp wt (doubleEnd (wt := wt) (P := P)) :=
  ⟨RotaBaxter.Double.isRotaBaxterOperator_doubleEnd hP.map_mul_rotaBaxter⟩
end Algebra
end RotaBaxterDouble

section Bimodule
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Left deformation action `x ▷_P m = P x * m - P (x * m)` associated to `P : A →ₗ[R] A`. -/
@[expose] def rbLeftAct (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x m ↦ P x * m - P (x * m))
    (fun _ _ _ ↦ by simp only [map_add, add_mul]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by simp only [mul_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_sub])

/-- Explicit formula for `RotaBaxter.rbLeftAct`. -/
theorem rbLeftAct_def (P : A →ₗ[R] A) (x : A) :
    ⇑(rbLeftAct P x) = fun m ↦ P x * m - P (x * m) := by rfl

/-- Evaluation formula `rbLeftAct P x m = P x * m - P (x * m)`. -/
@[simp, grind =] theorem rbLeftAct_apply (P : A →ₗ[R] A) (x m : A) :
    rbLeftAct P x m = P x * m - P (x * m) := by rfl

/-- Right deformation action `m ◁_P x = m * P x - P (m * x)` associated to `P : A →ₗ[R] A`. -/
@[expose] def rbRightAct (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun m x ↦ m * P x - P (m * x))
    (fun _ _ _ ↦ by simp only [add_mul, map_add]; abel)
    (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, mul_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_sub])

/-- Explicit formula for `RotaBaxter.rbRightAct`. -/
theorem rbRightAct_def (P : A →ₗ[R] A) (m : A) :
    ⇑(rbRightAct P m) = fun x ↦ m * P x - P (m * x) := by rfl

/-- Evaluation formula `rbRightAct P m x = m * P x - P (m * x)`. -/
@[simp, grind =] theorem rbRightAct_apply (P : A →ₗ[R] A) (m x : A) :
    rbRightAct P m x = m * P x - P (m * x) := by rfl

/-- Left module law `(x *_{wt} y) ▷_P m = x ▷_P (y ▷_P m)` over the double Rota–Baxter product. -/
theorem rbLeftAct_double (wt : R) (P : A →ₗ[R] A) [hP : IsRotaBaxterOp wt P] (x y m : A) :
    rbLeftAct P ((RotaBaxterDouble.ofDouble wt P).symm
        (RotaBaxterDouble.ofDouble wt P x * RotaBaxterDouble.ofDouble wt P y)) m =
      rbLeftAct P x (rbLeftAct P y m) := by
  rw [RotaBaxterDouble.symm_mul]; simp only [Equiv.symm_apply_apply]
  change P (x * P y + P x * y + wt • (x * y)) * m - P ((x * P y + P x * y + wt • (x * y)) * m) =
    P x * (P y * m - P (y * m)) - P (x * (P y * m - P (y * m)))
  have hxy : P (x * P y + P x * y + wt • (x * y)) = P x * P y := by
    rw [add_comm (x * P y)]; exact (hP.map_mul_rotaBaxter x y).symm
  rw [hxy, mul_sub, mul_sub, map_sub, hP.map_mul_rotaBaxter x (y * m)]
  simp only [add_mul, mul_assoc, smul_mul_assoc, map_add]; abel

/-- Right module law `(m ◁_P x) ◁_P y = m ◁_P (x *_{wt} y)` over the double Rota–Baxter product. -/
theorem rbRightAct_double (wt : R) (P : A →ₗ[R] A) [hP : IsRotaBaxterOp wt P] (m x y : A) :
    rbRightAct P (rbRightAct P m x) y =
      rbRightAct P m ((RotaBaxterDouble.ofDouble wt P).symm
        (RotaBaxterDouble.ofDouble wt P x * RotaBaxterDouble.ofDouble wt P y)) := by
  rw [RotaBaxterDouble.symm_mul]; simp only [Equiv.symm_apply_apply]
  change (m * P x - P (m * x)) * P y - P ((m * P x - P (m * x)) * y) =
    m * P (x * P y + P x * y + wt • (x * y)) - P (m * (x * P y + P x * y + wt • (x * y)))
  have hxy : P (x * P y + P x * y + wt • (x * y)) = P x * P y := by
    rw [add_comm (x * P y)]; exact (hP.map_mul_rotaBaxter x y).symm
  rw [hxy, sub_mul, sub_mul, map_sub, hP.map_mul_rotaBaxter (m * x) y]
  simp only [mul_add, mul_assoc, mul_smul_comm, map_add]; abel

/-- Associative bimodule compatibility `(x ▷_P m) ◁_P y = x ▷_P (m ◁_P y)` for `P`. -/
theorem rbLeftAct_rbRightAct_comm (wt : R) (P : A →ₗ[R] A) [hP : IsRotaBaxterOp wt P]
    (x m y : A) :
    rbRightAct P (rbLeftAct P x m) y = rbLeftAct P x (rbRightAct P m y) := by
  change (P x * m - P (x * m)) * P y - P ((P x * m - P (x * m)) * y) =
    P x * (m * P y - P (m * y)) - P (x * (m * P y - P (m * y)))
  rw [sub_mul, sub_mul, mul_sub, mul_sub, map_sub, map_sub,
    hP.map_mul_rotaBaxter (x * m) y, hP.map_mul_rotaBaxter x (m * y)]
  simp only [mul_assoc, map_add]; abel
end Bimodule

/-! ### Lie Rota–Baxter splittings into post-Lie and pre-Lie algebras -/

/-- Type synonym equipping a Lie algebra `L` with scaled Lie bracket `wt • ⁅x, y⁆` and post-Lie
operation `x ▷ y = ⁅P x, y⁆` induced by a Lie Rota–Baxter operator `P` of weight `wt`. -/
@[expose] def LieRotaBaxterPostLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (_wt : R) (_P : L →ₗ[R] L) : Type _ := L

namespace LieRotaBaxterPostLie

/-- Canonical equivalence between `L` and `LieRotaBaxterPostLie wt P`. -/
@[expose] def ofLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (wt : R) (P : L →ₗ[R] L) : L ≃ LieRotaBaxterPostLie wt P := Equiv.refl L

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {wt : R} {P : L →ₗ[R] L}

/-- Additive group structure on `LieRotaBaxterPostLie wt P` inherited from `L`. -/
instance instAddCommGroup : AddCommGroup (LieRotaBaxterPostLie wt P) :=
  inferInstanceAs (AddCommGroup L)

/-- `R`-module structure on `LieRotaBaxterPostLie wt P` inherited from `L`. -/
instance instModule : Module R (LieRotaBaxterPostLie wt P) := inferInstanceAs (Module R L)

/-- Scaled Lie bracket `⁅x, y⁆_{wt} = wt • ⁅x, y⁆` on `LieRotaBaxterPostLie wt P`. -/
instance instBracket : Bracket (LieRotaBaxterPostLie wt P) (LieRotaBaxterPostLie wt P) where
  bracket x y := ofLie wt P (wt • ⁅(ofLie wt P).symm x, (ofLie wt P).symm y⁆)

/-- The equivalence `(ofLie wt P).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : (ofLie wt P).symm 0 = 0 := rfl

/-- The equivalence `(ofLie wt P).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : LieRotaBaxterPostLie wt P) :
    (ofLie wt P).symm (x + y) = (ofLie wt P).symm x + (ofLie wt P).symm y := rfl

/-- The equivalence `(ofLie wt P).symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : LieRotaBaxterPostLie wt P) :
    (ofLie wt P).symm (x - y) = (ofLie wt P).symm x - (ofLie wt P).symm y := rfl

/-- The equivalence `(ofLie wt P).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : LieRotaBaxterPostLie wt P) :
    (ofLie wt P).symm (r • x) = r • (ofLie wt P).symm x := rfl

/-- Formula for the scaled Lie bracket on `LieRotaBaxterPostLie wt P` under `(ofLie wt P).symm`. -/
@[simp, grind =] theorem symm_lie (x y : LieRotaBaxterPostLie wt P) :
    (ofLie wt P).symm ⁅x, y⁆ = wt • ⁅(ofLie wt P).symm x, (ofLie wt P).symm y⁆ := rfl

/-- Scaled `LieRing` structure on `LieRotaBaxterPostLie wt P`. -/
instance instLieRing : LieRing (LieRotaBaxterPostLie wt P) where
  add_lie x y z := (ofLie wt P).symm.injective <| by simp [add_lie, smul_add]
  lie_add x y z := (ofLie wt P).symm.injective <| by simp [lie_add, smul_add]
  lie_self x := (ofLie wt P).symm.injective <| by simp
  leibniz_lie x y z := (ofLie wt P).symm.injective <| by
    simp only [symm_lie, symm_add, lie_smul, smul_lie]; rw [leibniz_lie, smul_add, smul_add]

/-- Scaled `LieAlgebra R` structure on `LieRotaBaxterPostLie wt P`. -/
instance instLieAlgebra : LieAlgebra R (LieRotaBaxterPostLie wt P) :=
  ⟨fun r x y ↦ (ofLie wt P).symm.injective <| by simp [lie_smul, smul_comm wt r]⟩

/-- Every Lie Rota–Baxter operator `P` of weight `wt` induces a `PostLieRing` structure on
`LieRotaBaxterPostLie wt P`. -/
instance instPostLieRing [hP : IsLieRotaBaxterOp wt P] :
    PostLieRing (LieRotaBaxterPostLie wt P) where
  tri x y := ofLie wt P ⁅P ((ofLie wt P).symm x), (ofLie wt P).symm y⁆
  add_tri x y z := (ofLie wt P).symm.injective <| by simp [map_add, add_lie]
  tri_add x y z := (ofLie wt P).symm.injective <| by simp [lie_add]
  tri_lie x y z := (ofLie wt P).symm.injective <| by
    let u := (ofLie wt P).symm x; let v := (ofLie wt P).symm y; let w := (ofLie wt P).symm z
    change ⁅P u, wt • ⁅v, w⁆⁆ = wt • ⁅⁅P u, v⁆, w⁆ + wt • ⁅v, ⁅P u, w⁆⁆
    rw [lie_smul, leibniz_lie, smul_add]
  lie_tri x y z := (ofLie wt P).symm.injective <| by
    let u := (ofLie wt P).symm x; let v := (ofLie wt P).symm y; let w := (ofLie wt P).symm z
    change ⁅P (wt • ⁅u, v⁆), w⁆ =
      (⁅P ⁅P v, u⁆, w⁆ - ⁅P v, ⁅P u, w⁆⁆) - (⁅P ⁅P u, v⁆, w⁆ - ⁅P u, ⁅P v, w⁆⁆)
    have hjac := (lie_lie (P u) (P v) w).symm
    have hskew : ⁅P v, u⁆ = -⁅u, P v⁆ := (lie_skew _ _).symm
    rw [hskew, map_neg, neg_lie, map_smul]
    have hlin : -⁅P ⁅u, P v⁆, w⁆ - ⁅P v, ⁅P u, w⁆⁆ - (⁅P ⁅P u, v⁆, w⁆ - ⁅P u, ⁅P v, w⁆⁆) =
        ⁅⁅P u, P v⁆ - P (⁅P u, v⁆ + ⁅u, P v⁆), w⁆ := by
      rw [map_add, sub_lie, add_lie, ← hjac]; abel
    rw [hlin, hP.map_lie_rotaBaxter u v, map_add, map_smul]; simp only [add_sub_cancel_left]

/-- Formula for the post-Lie product `PostLieRing.tri` on `LieRotaBaxterPostLie wt P`. -/
@[simp, grind =] theorem symm_tri [IsLieRotaBaxterOp wt P] (x y : LieRotaBaxterPostLie wt P) :
    (ofLie wt P).symm (PostLieRing.tri x y) = ⁅P ((ofLie wt P).symm x), (ofLie wt P).symm y⁆ := rfl

/-- Every Lie Rota–Baxter operator `P` of weight `wt` makes `LieRotaBaxterPostLie wt P` a
`PostLieAlgebra R`. -/
instance instPostLieAlgebra [IsLieRotaBaxterOp wt P] :
    PostLieAlgebra R (LieRotaBaxterPostLie wt P) where
  smul_tri r x y := (ofLie wt P).symm.injective <| by simp [map_smul, smul_lie]
  tri_smul r x y := (ofLie wt P).symm.injective <| by simp [lie_smul]

/-- Formula for the sub-adjacent Lie bracket on `SubAdjacentLie (LieRotaBaxterPostLie wt P)`. -/
theorem symm_subAdjacent_lie [IsLieRotaBaxterOp wt P]
    (x y : SubAdjacentLie (LieRotaBaxterPostLie wt P)) :
    (ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm ⁅x, y⁆) =
      ⁅P ((ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x)),
          (ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm y)⁆ +
        ⁅(ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x),
          P ((ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm y))⁆ +
        wt • ⁅(ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x),
          (ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm y)⁆ := by
  let u := (ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x)
  let v := (ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm y)
  simp only [SubAdjacentLie.symm_lie, symm_sub, symm_add, symm_lie, symm_tri]
  have hskew : -⁅P v, u⁆ = ⁅u, P v⁆ := lie_skew _ _
  change wt • ⁅u, v⁆ + ⁅P u, v⁆ - ⁅P v, u⁆ = ⁅P u, v⁆ + ⁅u, P v⁆ + wt • ⁅u, v⁆
  rw [sub_eq_add_neg, hskew]; abel

/-- A Lie Rota–Baxter operator `P` of weight `wt` is a Lie algebra homomorphism from
`SubAdjacentLie (LieRotaBaxterPostLie wt P)` into `L`. -/
@[expose] def subAdjacentToTargetLieHom [hP : IsLieRotaBaxterOp wt P] :
    SubAdjacentLie (LieRotaBaxterPostLie wt P) →ₗ⁅R⁆ L where
  toFun x := P ((ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x))
  map_add' _ _ := map_add P _ _
  map_smul' r _ := map_smul P r _
  map_lie' {x y} := by rw [symm_subAdjacent_lie, ← hP.map_lie_rotaBaxter]

/-- Applying `subAdjacentToTargetLieHom` evaluates `P` on the underlying element of `L`. -/
@[simp, grind =] theorem subAdjacentToTargetLieHom_apply [IsLieRotaBaxterOp wt P]
    (x : SubAdjacentLie (LieRotaBaxterPostLie wt P)) :
    subAdjacentToTargetLieHom (wt := wt) (P := P) x =
      P ((ofLie wt P).symm (SubAdjacentLie.ofSubAdjacent.symm x)) := by rfl
end LieRotaBaxterPostLie

/-- Type synonym equipping a Lie algebra `L` with `x * y = ⁅P x, y⁆`, which forms a left pre-Lie
algebra whenever `P` is a Lie Rota–Baxter operator of weight `0`. -/
@[expose] def LieRotaBaxterPreLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (_P : L →ₗ[R] L) : Type _ := L

namespace LieRotaBaxterPreLie

/-- Canonical equivalence between `L` and `LieRotaBaxterPreLie P`. -/
@[expose] def ofLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P : L →ₗ[R] L) : L ≃ LieRotaBaxterPreLie P := Equiv.refl L

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {P : L →ₗ[R] L}

/-- Additive group structure on `LieRotaBaxterPreLie P` inherited from `L`. -/
instance instAddCommGroup : AddCommGroup (LieRotaBaxterPreLie P) := inferInstanceAs (AddCommGroup L)

/-- `R`-module structure on `LieRotaBaxterPreLie P` inherited from `L`. -/
instance instModule : Module R (LieRotaBaxterPreLie P) := inferInstanceAs (Module R L)

/-- Pre-Lie multiplication `x * y = ⁅P x, y⁆` on `LieRotaBaxterPreLie P`. -/
instance instMul : Mul (LieRotaBaxterPreLie P) where
  mul x y := ofLie P ⁅P ((ofLie P).symm x), (ofLie P).symm y⁆

/-- The equivalence `(ofLie P).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : (ofLie P).symm 0 = 0 := rfl

/-- The equivalence `(ofLie P).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : LieRotaBaxterPreLie P) :
    (ofLie P).symm (x + y) = (ofLie P).symm x + (ofLie P).symm y := rfl

/-- The equivalence `(ofLie P).symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : LieRotaBaxterPreLie P) :
    (ofLie P).symm (x - y) = (ofLie P).symm x - (ofLie P).symm y := rfl

/-- The equivalence `(ofLie P).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : LieRotaBaxterPreLie P) :
    (ofLie P).symm (r • x) = r • (ofLie P).symm x := rfl

/-- Formula for the pre-Lie product on `LieRotaBaxterPreLie P` under `(ofLie P).symm`. -/
@[simp, grind =] theorem symm_mul (x y : LieRotaBaxterPreLie P) :
    (ofLie P).symm (x * y) = ⁅P ((ofLie P).symm x), (ofLie P).symm y⁆ := rfl

/-- Distributive non-unital non-associative ring structure on `LieRotaBaxterPreLie P`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (LieRotaBaxterPreLie P) where
  left_distrib x y z := (ofLie P).symm.injective <| by simp [lie_add]
  right_distrib x y z := (ofLie P).symm.injective <| by simp [map_add, add_lie]
  zero_mul x := (ofLie P).symm.injective <| by simp
  mul_zero x := (ofLie P).symm.injective <| by simp

/-- A weight-zero Lie Rota–Baxter operator `P` equips `LieRotaBaxterPreLie P` with a
`LeftPreLieRing` structure via `x * y = ⁅P x, y⁆`. -/
instance instLeftPreLieRing [IsLieRotaBaxterOp (0 : R) P] :
    LeftPreLieRing (LieRotaBaxterPreLie P) where
  __ := (inferInstance : NonUnitalNonAssocRing (LieRotaBaxterPreLie P))
  assoc_symm' x y z := (ofLie P).symm.injective <| by
    let u := (ofLie P).symm x; let v := (ofLie P).symm y; let w := (ofLie P).symm z
    change ⁅P ⁅P u, v⁆, w⁆ - ⁅P u, ⁅P v, w⁆⁆ = ⁅P ⁅P v, u⁆, w⁆ - ⁅P v, ⁅P u, w⁆⁆
    have hjac := (lie_lie (P u) (P v) w).symm
    have hskew : ⁅P v, u⁆ = -⁅u, P v⁆ := (lie_skew _ _).symm
    have hrb := IsLieRotaBaxterOp.map_lie_rotaBaxter (wt := (0 : R)) (P := P) u v
    rw [zero_smul, add_zero, map_add] at hrb
    rw [hskew, map_neg, neg_lie, ← sub_eq_zero]
    have hlin : (⁅P ⁅P u, v⁆, w⁆ - ⁅P u, ⁅P v, w⁆⁆) - (-⁅P ⁅u, P v⁆, w⁆ - ⁅P v, ⁅P u, w⁆⁆) =
        ⁅P ⁅P u, v⁆ + P ⁅u, P v⁆ - ⁅P u, P v⁆, w⁆ := by rw [sub_lie, add_lie, ← hjac]; abel
    rw [hlin, hrb, sub_self, zero_lie]

/-- A weight-zero Lie Rota–Baxter operator `P` equips `LieRotaBaxterPreLie P` with a
`LeftPreLieAlgebra R` structure. -/
instance instLeftPreLieAlgebra [IsLieRotaBaxterOp (0 : R) P] :
    LeftPreLieAlgebra R (LieRotaBaxterPreLie P) where
  smul_assoc r x y := (ofLie P).symm.injective <| by simp [map_smul, smul_lie]
  smul_comm r x y := (ofLie P).symm.injective <| by simp [lie_smul]
end LieRotaBaxterPreLie

/-! ### Non-vacuity and separation witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- First-coordinate projection `(a, b) ↦ (a, 0)` on the product algebra `R × R`, factored onto
`RotaBaxter.fstProjProd`. -/
@[expose] def fstProjEnd : (R × R) →ₗ[R] R × R :=
  RotaBaxter.fstProjProd R

/-- Evaluation formula `fstProjEnd R p = (p.1, 0)`. -/
@[simp, grind =] theorem fstProjEnd_apply (p : R × R) : fstProjEnd R p = (p.1, 0) :=
  RotaBaxter.fstProjProd_apply R p

/-- First-coordinate projection `(a, b) ↦ (a, 0)` on `R × R` has Rota–Baxter weight `-1`. -/
instance instIsRotaBaxterOpFstProjEnd : IsRotaBaxterOp (-1 : R) (fstProjEnd R) :=
  ⟨RotaBaxter.isRotaBaxterOperator_fstProjProd R⟩

/-- Over any nontrivial commutative ring `R`, `fstProjEnd R` is nonzero. -/
theorem fstProjEnd_ne_zero [Nontrivial R] : fstProjEnd R ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); simp [fstProjEnd_apply] at h1

/-- Strictly upper-triangular corner map `M ↦ M 1 0 • E_{0,1}` on `2 × 2` matrices over `R`. -/
@[expose]
def lowerToUpperMatrixEnd : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := Matrix.of ![![0, M 1 0], ![0, 0]]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Evaluation formula for `lowerToUpperMatrixEnd R`. -/
@[simp, grind =] theorem lowerToUpperMatrixEnd_apply (M : Matrix (Fin 2) (Fin 2) R) :
    lowerToUpperMatrixEnd R M = Matrix.of ![![0, M 1 0], ![0, 0]] := by rfl

/-- `lowerToUpperMatrixEnd R` has Rota–Baxter weight `0` on `Matrix (Fin 2) (Fin 2) R`. -/
instance instIsRotaBaxterOpLowerToUpperMatrixEnd :
    IsRotaBaxterOp (0 : R) (lowerToUpperMatrixEnd R) where
  map_mul_rotaBaxter X Y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lowerToUpperMatrixEnd_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]

/-- Over any nontrivial commutative ring `R`, `lowerToUpperMatrixEnd R` is nonzero. -/
theorem lowerToUpperMatrixEnd_ne_zero [Nontrivial R] : lowerToUpperMatrixEnd R ≠ 0 := fun h ↦ by
  have h1 := congr_fun₂ (congrArg Matrix.of.symm
    (LinearMap.congr_fun h (Matrix.of ![![0, 0], ![1, 0]]))) 0 1
  simp [lowerToUpperMatrixEnd_apply] at h1

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` admits a nonzero
weight-zero associative Rota–Baxter operator. -/
theorem exists_nontrivial_isRotaBaxterOp_zero [Nontrivial R] :
    ∃ P : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R,
      P ≠ 0 ∧ IsRotaBaxterOp (0 : R) P :=
  ⟨lowerToUpperMatrixEnd R, lowerToUpperMatrixEnd_ne_zero R, inferInstance⟩

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), `LinearMap.id` on `R`
is not a Rota–Baxter operator of weight `0`. -/
theorem not_isRotaBaxterOp_zero_id [Nontrivial R] :
    ¬ IsRotaBaxterOp (0 : R) (LinearMap.id : R →ₗ[R] R) := fun h ↦ by
  have h1 := h.map_mul_rotaBaxter 1 1
  simp only [LinearMap.id_coe, id_eq, mul_one, zero_smul, add_zero] at h1
  have h0 : (1 : R) = 0 := by
    have := sub_eq_zero_of_eq h1.symm; rwa [add_sub_cancel_right] at this
  exact one_ne_zero h0

section LieWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing

/-- On the commutator Lie algebra `Matrix (Fin 2) (Fin 2) R`, `lowerToUpperMatrixEnd R` is a Lie
Rota–Baxter operator of weight `0`. -/
instance instIsLieRotaBaxterOpLowerToUpperMatrixEnd :
    IsLieRotaBaxterOp (0 : R) (lowerToUpperMatrixEnd R) where
  map_lie_rotaBaxter X Y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lowerToUpperMatrixEnd_apply, LieRing.of_associative_ring_bracket,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` admits a nonzero
weight-zero Lie Rota–Baxter operator. -/
theorem exists_nontrivial_isLieRotaBaxterOp_zero [Nontrivial R] :
    ∃ P : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R,
      P ≠ 0 ∧ IsLieRotaBaxterOp (0 : R) P :=
  ⟨lowerToUpperMatrixEnd R, lowerToUpperMatrixEnd_ne_zero R, inferInstance⟩

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), `LinearMap.id` on
`Matrix (Fin 2) (Fin 2) R` is not a Lie Rota–Baxter operator of weight `0`. -/
theorem not_isLieRotaBaxterOp_zero_id [Nontrivial R] :
    ¬ IsLieRotaBaxterOp (0 : R)
      (LinearMap.id : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
  have h01 := congr_fun₂ (congrArg Matrix.of.symm
    (h.map_lie_rotaBaxter (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![0, 1], ![0, 0]]))) 0 1
  simp only [LinearMap.id_coe, id_eq, zero_smul, add_zero,
    LieRing.of_associative_ring_bracket] at h01
  norm_num at h01
  have h0 : (1 : R) = 0 := by
    have h01' : (1 : R) = 1 + 1 := by simpa [one_add_one_eq_two] using h01
    have := sub_eq_zero_of_eq h01'.symm; rwa [add_sub_cancel_right] at this
  exact one_ne_zero h0
end LieWitnesses

end Witnesses

end RotaBaxter
