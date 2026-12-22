module

public import PaperLib.Analysis.OperatorSpace.OperatorSystem

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Choi–Effros C⋆-Algebras of UCP Idempotents and the Kadison–Choi Isomorphism Theorem

This module formalizes under standard Lean axioms the Choi–Effros C⋆-algebra structure on the
fixed-point space of a unital completely positive idempotent endomorphism on a unital complex
C⋆-algebra, its spectral and matrix order compatibility with the ambient C⋆-algebra, and the
Kadison–Choi `⋆`-algebra isomorphism theorem for unital completely positive bijections with
completely positive inverses:

1. **Bundled UCP idempotents**
   (`CompletelyPositiveMap.UCPIdempotent`,
   `CompletelyPositiveMap.UCPIdempotent.cstarMatrixMap`): bundled unital completely
   positive idempotents $P \colon M \to_{\mathrm{CP}} M$ (`P 1 = 1`, `P (P x) = P x`),
   entrywise matrix amplification via `CompletelyPositiveMap.mapCStarMatrix`, contractivity
   `‖P x‖ ≤ ‖x‖`, Kadison–Schwarz inequality, and Choi–Effros kernel-product vanishing.
2. **Choi–Effros C⋆-algebra of a UCP idempotent**
   (`CompletelyPositiveMap.UCPIdempotent.ChoiEffros`): the fixed-point space
   $\{x \in M \mid P(x) = x\}$ equipped with the ambient vector-space operations, involution, and
   norm together with the compressed multiplication $x \cdot_P y \coloneqq P(xy)$ forms a unital
   complex C⋆-algebra (and a commutative C⋆-algebra whenever $M$ is commutative).
3. **Spectral order, matrix order compatibility, canonical UCP maps, and `⋆`-homomorphism
   lifting** (`CompletelyPositiveMap.UCPIdempotent.partialOrder_eq_spectralOrder`,
   `CompletelyPositiveMap.UCPIdempotent.cstarMatrixChoiEffrosEquiv`,
   `CompletelyPositiveMap.UCPIdempotent.cstarMatrix_nonneg_iff`,
   `CompletelyPositiveMap.UCPIdempotent.choiEffrosSubtype`,
   `CompletelyPositiveMap.UCPIdempotent.choiEffrosProj`,
   `CompletelyPositiveMap.UCPIdempotent.liftStarAlgHom`): the spectral partial order on
   `P.ChoiEffros` coincides with the ambient order (`x ≤ y ↔ x.val ≤ y.val`) at every matrix level
   `CStarMatrix (Fin k) (Fin k) P.ChoiEffros`, both the inclusion into $M$ and the projection
   $x \mapsto P(x)$ are unital completely positive maps, and unital `⋆`-homomorphisms into $M$
   landing in the fixed-point space lift to `P.ChoiEffros`.
4. **Kadison–Choi UCP order-isomorphism theorem and non-multiplicative separating witness**
   (`CompletelyPositiveMap.starAlgEquivOfUCPBijective`,
   `CompletelyPositiveMap.stateGraphIdempotent`,
   `CompletelyPositiveMap.stateGraphIdempotent_mul_ne_ambient_mul`,
   `CompletelyPositiveMap.stateGraphIdempotentChoiEffrosEquiv`): mutually inverse unital
   completely positive maps between unital C⋆-algebras are automatically `⋆`-algebra isomorphisms,
   whereas a concrete UCP idempotent on $M_2(\mathbb{C}) \times \mathbb{C}$ exhibits fixed points
   whose Choi–Effros product strictly differs from their ambient product.

## Main declarations

- `CompletelyPositiveMap.UCPIdempotent`: bundled unital completely positive idempotent on a unital
  C⋆-algebra, with `id` and `cstarMatrixMap`.
- `CompletelyPositiveMap.UCPIdempotent.ChoiEffros`: the Choi–Effros C⋆-algebra of fixed points of
  a `UCPIdempotent`, with `CStarAlgebra`, `CommCStarAlgebra`, `PartialOrder`, and
  `StarOrderedRing` instances.
- `CompletelyPositiveMap.UCPIdempotent.cstarMatrixChoiEffrosEquiv`,
  `CompletelyPositiveMap.UCPIdempotent.cstarMatrix_nonneg_iff`: matrix `⋆`-isomorphism with the
  amplified Choi–Effros algebra and matrix order compatibility.
- `CompletelyPositiveMap.UCPIdempotent.choiEffrosSubtype`,
  `CompletelyPositiveMap.UCPIdempotent.choiEffrosProj`,
  `CompletelyPositiveMap.UCPIdempotent.liftStarAlgHom`: canonical UCP inclusion, UCP projection,
  and fixed-point `⋆`-homomorphism lifting.
- `CompletelyPositiveMap.starAlgEquivOfUCPBijective`: Kadison–Choi `⋆`-isomorphism theorem for
  mutually inverse unital completely positive maps.
- `CompletelyPositiveMap.stateGraphIdempotent`,
  `CompletelyPositiveMap.stateGraphIdempotent_mul_ne_ambient_mul`,
  `CompletelyPositiveMap.stateGraphIdempotentChoiEffrosEquiv`: explicit noncommutative witness on
  `CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ` separating the Choi–Effros product from ambient
  multiplication.

## References

* Vrej Zarikian, *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian
  C*-Inclusions*, arXiv:2011.13460 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

/-! ### UCP Idempotents -/

/-- A bundled unital completely positive idempotent endomorphism $P \colon M \to_{\mathrm{CP}} M$
on a unital C⋆-algebra $M$, satisfying $P(1) = 1$ and $P(P(x)) = P(x)$ for all $x \in M$. -/
structure UCPIdempotent (M : Type*) [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    extends M →CP M where
  /-- Unitality $P(1) = 1$. -/
  map_one' : toCompletelyPositiveMap 1 = 1
  /-- Idempotence $P(P(x)) = P(x)$ for every $x \in M$. -/
  idem' : ∀ x : M, toCompletelyPositiveMap (toCompletelyPositiveMap x) = toCompletelyPositiveMap x

namespace UCPIdempotent

section Basic
variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]

/-- Function coercion for a bundled unital completely positive idempotent. -/
instance instFunLike : FunLike (UCPIdempotent M) M M where
  coe P := P.toCompletelyPositiveMap
  coe_injective P Q h := by cases P; cases Q; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {P Q : UCPIdempotent M} (h : ∀ x : M, P x = Q x) : P = Q := DFunLike.ext P Q h

@[simp, grind =] theorem toCompletelyPositiveMap_apply (P : UCPIdempotent M) (x : M) :
    P.toCompletelyPositiveMap x = P x := by rfl

/-- Complex linearity of a bundled unital completely positive idempotent. -/
instance instLinearMapClass : LinearMapClass (UCPIdempotent M) ℂ M M where
  map_add P := map_add P.toCompletelyPositiveMap
  map_smulₛₗ P := map_smulₛₗ P.toCompletelyPositiveMap

/-- Unitality class instance for `UCPIdempotent`. -/
instance instOneHomClass : OneHomClass (UCPIdempotent M) M M := ⟨fun P ↦ P.map_one'⟩

/-- Adjoint preservation class instance for `UCPIdempotent`. -/
instance instStarHomClass : StarHomClass (UCPIdempotent M) M M :=
  ⟨fun P x ↦ (P.toCompletelyPositiveMap.isNPositive 1).map_star Nat.one_pos x⟩

/-- Complete positivity class instance for `UCPIdempotent`. -/
instance instCompletelyPositiveMapClass : CompletelyPositiveMapClass (UCPIdempotent M) M M :=
  ⟨fun P ↦ P.toCompletelyPositiveMap.map_cstarMatrix_nonneg'⟩

@[simp, grind =] theorem idem (P : UCPIdempotent M) (x : M) : P (P x) = P x := P.idem' x

/-- Every unital completely positive idempotent is continuous. -/
theorem continuous (P : UCPIdempotent M) : Continuous P := P.toCompletelyPositiveMap.continuous

/-- Every unital completely positive idempotent is norm-contractive: $\|P(x)\| \le \|x\|$. -/
theorem norm_apply_le (P : UCPIdempotent M) (x : M) : ‖P x‖ ≤ ‖x‖ :=
  CompletelyPositiveMapClass.norm_map_le_of_map_one P (map_one P) x

/-- Kadison–Schwarz inequality $P(x)^* P(x) \le P(x^* x)$ for a `UCPIdempotent`. -/
theorem star_map_mul_map_le (P : UCPIdempotent M) (x : M) :
    star (P x) * P x ≤ P (star x * x) :=
  CompletelyPositiveMapClass.star_map_mul_map_le_of_map_one P (map_one P) x

/-- Choi–Effros kernel-product vanishing for a `UCPIdempotent`: if $P(a) = a$ and $P(x) = 0$, then
$P(ax) = 0$ and $P(xa) = 0$. -/
theorem map_mul_eq_zero_of_eq_zero {P : UCPIdempotent M} {a x : M} (ha : P a = a) (hx : P x = 0) :
    P (a * x) = 0 ∧ P (x * a) = 0 :=
  P.toCompletelyPositiveMap.map_mul_eq_zero_of_idempotent (map_one P) P.idem ha hx

variable (M) in
/-- The identity map on a unital C⋆-algebra as a `UCPIdempotent`. -/
def id : UCPIdempotent M where
  toCompletelyPositiveMap := CompletelyPositiveMap.ofIsNPositive LinearMap.id TauCeti.IsNPositive.id
  map_one' := by simp [CompletelyPositiveMap.coe_ofIsNPositive]
  idem' _ := by simp [CompletelyPositiveMap.coe_ofIsNPositive]

@[simp, grind =] theorem id_apply (x : M) : UCPIdempotent.id M x = x := by
  rw [← toCompletelyPositiveMap_apply]
  simp [UCPIdempotent.id, CompletelyPositiveMap.coe_ofIsNPositive]

/-- Entrywise amplification of a `UCPIdempotent` to `CStarMatrix n n M`. -/
def cstarMatrixMap (P : UCPIdempotent M) (n : Type*) [Fintype n] [DecidableEq n] :
    UCPIdempotent (CStarMatrix n n M) where
  toCompletelyPositiveMap := P.toCompletelyPositiveMap.mapCStarMatrix n
  map_one' := by
    ext i j
    rw [CompletelyPositiveMap.mapCStarMatrix_apply, CStarMatrix.map_apply]
    change P ((1 : CStarMatrix n n M) i j) = (1 : CStarMatrix n n M) i j
    simp only [CStarMatrix.one_apply]; split_ifs <;> simp
  idem' X := by
    ext i j
    simp only [CompletelyPositiveMap.mapCStarMatrix_apply, CStarMatrix.map_apply]
    exact P.idem (X i j)

@[simp, grind =] theorem cstarMatrixMap_apply (P : UCPIdempotent M) {n : Type*} [Fintype n]
    [DecidableEq n] (X : CStarMatrix n n M) : P.cstarMatrixMap n X = X.map P := by
  change (P.toCompletelyPositiveMap.mapCStarMatrix n) X = X.map P
  rw [CompletelyPositiveMap.mapCStarMatrix_apply]
  rfl

@[simp, grind =] theorem cstarMatrixMap_entry (P : UCPIdempotent M) {n : Type*} [Fintype n]
    [DecidableEq n] (X : CStarMatrix n n M) (i j : n) :
    P.cstarMatrixMap n X i j = P (X i j) := by
  rw [cstarMatrixMap_apply, CStarMatrix.map_apply]

/-! ### The Choi–Effros C⋆-Algebra on Fixed Points -/

/-- The **Choi–Effros C⋆-algebra** associated to a unital completely positive idempotent
$P \colon M \to_{\mathrm{CP}} M$: its underlying elements are the fixed points $P(x) = x$ in $M$,
with compressed multiplication $x \cdot_P y \coloneqq P(xy)$ and ambient linear, involutive, norm,
and order structures. -/
@[ext] structure ChoiEffros (P : UCPIdempotent M) where
  /-- Ambient element in $M$. -/
  val : M
  /-- Fixed-point property $P(\mathrm{val}) = \mathrm{val}$. -/
  map_val : P val = val

namespace ChoiEffros
variable {P : UCPIdempotent M}

@[simp, grind =] theorem map_val_eq (x : P.ChoiEffros) : P x.val = x.val := x.map_val

/-- Zero element of `P.ChoiEffros`. -/
instance instZero : Zero P.ChoiEffros := ⟨⟨0, map_zero P⟩⟩

/-- Multiplicative identity of `P.ChoiEffros`, given by the ambient unit $1 \in M$. -/
instance instOne : One P.ChoiEffros := ⟨⟨1, map_one P⟩⟩

/-- Addition in `P.ChoiEffros` inherited from $M$. -/
instance instAdd : Add P.ChoiEffros :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [map_add, x.map_val, y.map_val]⟩⟩

/-- Negation in `P.ChoiEffros` inherited from $M$. -/
instance instNeg : Neg P.ChoiEffros := ⟨fun x ↦ ⟨-x.val, by rw [map_neg, x.map_val]⟩⟩

/-- Subtraction in `P.ChoiEffros` inherited from $M$. -/
instance instSub : Sub P.ChoiEffros :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [map_sub, x.map_val, y.map_val]⟩⟩

/-- Scalar multiplication by natural numbers on `P.ChoiEffros`. -/
instance instSMulNat : SMul ℕ P.ChoiEffros :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [map_nsmul, x.map_val]⟩⟩

/-- Scalar multiplication by integers on `P.ChoiEffros`. -/
instance instSMulInt : SMul ℤ P.ChoiEffros :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [map_zsmul, x.map_val]⟩⟩

/-- Scalar multiplication by real numbers on `P.ChoiEffros`. -/
instance instSMulReal : SMul ℝ P.ChoiEffros :=
  ⟨fun r x ↦ ⟨r • x.val, by simp only [← Complex.coe_smul, map_smul, x.map_val]⟩⟩

/-- Scalar multiplication by complex numbers on `P.ChoiEffros`. -/
instance instSMulComplex : SMul ℂ P.ChoiEffros :=
  ⟨fun c x ↦ ⟨c • x.val, by rw [map_smul, x.map_val]⟩⟩

/-- Compressed Choi–Effros multiplication $x \cdot_P y \coloneqq P(xy)$. -/
instance instMul : Mul P.ChoiEffros := ⟨fun x y ↦ ⟨P (x.val * y.val), P.idem _⟩⟩

/-- Adjoint operation on `P.ChoiEffros` inherited from $M$. -/
instance instStar : Star P.ChoiEffros := ⟨fun x ↦ ⟨star x.val, by rw [map_star, x.map_val]⟩⟩

/-- Natural number cast on `P.ChoiEffros`. -/
instance instNatCast : NatCast P.ChoiEffros :=
  ⟨fun n ↦ ⟨n, by rw [← Nat.smul_one_eq_cast, map_nsmul, map_one]⟩⟩

/-- Integer cast on `P.ChoiEffros`. -/
instance instIntCast : IntCast P.ChoiEffros :=
  ⟨fun n ↦ ⟨n, by rw [← Int.smul_one_eq_cast, map_zsmul, map_one]⟩⟩

@[simp, grind =] theorem val_zero : (0 : P.ChoiEffros).val = 0 := by rfl

@[simp, grind =] theorem val_one : (1 : P.ChoiEffros).val = 1 := by rfl

@[simp, grind =] theorem val_add (x y : P.ChoiEffros) : (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_neg (x : P.ChoiEffros) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem val_sub (x y : P.ChoiEffros) : (x - y).val = x.val - y.val := by rfl

theorem val_nsmul (n : ℕ) (x : P.ChoiEffros) : (n • x).val = n • x.val := by rfl

theorem val_zsmul (n : ℤ) (x : P.ChoiEffros) : (n • x).val = n • x.val := by rfl

@[simp, grind =]
theorem val_smul_real (r : ℝ) (x : P.ChoiEffros) : (r • x).val = r • x.val := by rfl

@[simp, grind =] theorem val_smul (c : ℂ) (x : P.ChoiEffros) : (c • x).val = c • x.val := by rfl

@[simp, grind =] theorem val_mul (x y : P.ChoiEffros) : (x * y).val = P (x.val * y.val) := by rfl

@[simp, grind =] theorem val_star (x : P.ChoiEffros) : (star x).val = star x.val := by rfl

@[simp, grind =] theorem val_natCast (n : ℕ) : ((n : P.ChoiEffros)).val = n := by rfl

@[simp, grind =] theorem val_intCast (n : ℤ) : ((n : P.ChoiEffros)).val = n := by rfl

theorem val_injective : Function.Injective (ChoiEffros.val : P.ChoiEffros → M) :=
  fun _ _ ↦ ChoiEffros.ext

/-- Additive abelian group structure on `P.ChoiEffros`. -/
instance instAddCommGroup : AddCommGroup P.ChoiEffros :=
  val_injective.addCommGroup _ val_zero val_add val_neg val_sub (fun x n ↦ val_nsmul n x)
    (fun x n ↦ val_zsmul n x)

/-- Real vector space structure on `P.ChoiEffros`. -/
instance instModuleReal : Module ℝ P.ChoiEffros :=
  val_injective.module ℝ { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    val_smul_real

/-- Complex vector space structure on `P.ChoiEffros`. -/
instance instModuleComplex : Module ℂ P.ChoiEffros :=
  val_injective.module ℂ { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } val_smul

private lemma mul_assoc_choiEffros (x y z : P.ChoiEffros) : (x * y) * z = x * (y * z) := by
  ext; simp only [val_mul]
  have hleft : P (x.val * y.val * z.val) = P (P (x.val * y.val) * z.val) := by
    have hz := (P.map_mul_eq_zero_of_eq_zero z.map_val
      (x := x.val * y.val - P (x.val * y.val)) (by rw [map_sub, P.idem, sub_self])).2
    rwa [sub_mul, map_sub, sub_eq_zero] at hz
  have hright : P (x.val * (y.val * z.val)) = P (x.val * P (y.val * z.val)) := by
    have hx := (P.map_mul_eq_zero_of_eq_zero x.map_val
      (x := y.val * z.val - P (y.val * z.val)) (by rw [map_sub, P.idem, sub_self])).1
    rwa [mul_sub, map_sub, sub_eq_zero] at hx
  rw [← hleft, ← hright, mul_assoc]

/-- Associative unital ring structure on `P.ChoiEffros` with compressed multiplication. -/
instance instRing : Ring P.ChoiEffros where
  __ := instAddCommGroup; __ := instOne; __ := instMul; __ := instNatCast; __ := instIntCast
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  one_mul x := by ext; simp [x.map_val]
  mul_one x := by ext; simp [x.map_val]
  left_distrib _ _ _ := by ext; simp [mul_add]
  right_distrib _ _ _ := by ext; simp [add_mul]
  mul_assoc := by exact mul_assoc_choiEffros
  natCast_zero := by ext; simp
  natCast_succ _ := by ext; simp
  intCast_ofNat _ := by ext; simp
  intCast_negSucc _ := by ext; simp

/-- Involutive `⋆`-ring structure on `P.ChoiEffros`. -/
instance instStarRing : StarRing P.ChoiEffros where
  star_involutive _ := by ext; simp
  star_mul x y := by ext; simp only [val_star, val_mul]; rw [← map_star P, star_mul]
  star_add _ _ := by ext; simp

/-- Complex algebra structure on `P.ChoiEffros`. -/
instance instAlgebraComplex : Algebra ℂ P.ChoiEffros :=
  Algebra.ofModule (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

/-- Real algebra structure on `P.ChoiEffros`. -/
instance instAlgebraReal : Algebra ℝ P.ChoiEffros :=
  Algebra.ofModule
    (fun r x y ↦ by
      ext; change P ((r • x.val) * y.val) = r • P (x.val * y.val)
      rw [smul_mul_assoc, ← Complex.coe_smul, map_smul, Complex.coe_smul])
    (fun r x y ↦ by
      ext; change P (x.val * (r • y.val)) = r • P (x.val * y.val)
      rw [mul_smul_comm, ← Complex.coe_smul, map_smul, Complex.coe_smul])

/-- Scalar tower compatibility `IsScalarTower ℝ ℂ P.ChoiEffros`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ P.ChoiEffros :=
  ⟨fun r c x ↦ ChoiEffros.ext (smul_assoc r c x.val)⟩

/-- Compatibility of `star` with complex scalar multiplication on `P.ChoiEffros`. -/
instance instStarModuleComplex : StarModule ℂ P.ChoiEffros := ⟨fun _ _ ↦ by ext; simp⟩

/-- Norm on `P.ChoiEffros` inherited from $M$. -/
instance instNorm : Norm P.ChoiEffros := ⟨fun x ↦ ‖x.val‖⟩

/-- Normed abelian group structure on `P.ChoiEffros` induced by `val : P.ChoiEffros → M`. -/
instance instNormedAddCommGroup : NormedAddCommGroup P.ChoiEffros :=
  NormedAddCommGroup.induced P.ChoiEffros M
    ({ toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : P.ChoiEffros →+ M)
    val_injective

theorem norm_def (x : P.ChoiEffros) : ‖x‖ = ‖x.val‖ := by rfl

theorem dist_def (x y : P.ChoiEffros) : dist x y = dist x.val y.val := by rfl

/-- Real normed space structure on `P.ChoiEffros`. -/
instance instNormedSpaceReal : NormedSpace ℝ P.ChoiEffros := ⟨fun r x ↦ (norm_smul r x.val).le⟩

/-- Complex normed space structure on `P.ChoiEffros`. -/
instance instNormedSpaceComplex : NormedSpace ℂ P.ChoiEffros := ⟨fun c x ↦ (norm_smul c x.val).le⟩

/-- Normed ring structure on `P.ChoiEffros`. -/
instance instNormedRing : NormedRing P.ChoiEffros where
  dist_eq x y := dist_eq_norm_neg_add x y
  norm_mul_le x y := (P.norm_apply_le (x.val * y.val)).trans (norm_mul_le x.val y.val)

/-- Complex normed algebra structure on `P.ChoiEffros`. -/
instance instNormedAlgebraComplex : NormedAlgebra ℂ P.ChoiEffros :=
  ⟨fun c x ↦ (norm_smul c x.val).le⟩

/-- The C⋆-identity $\|x^* x\| = \|x\| \, \|x\|$ on `P.ChoiEffros`. -/
instance instCStarRing : CStarRing P.ChoiEffros where
  norm_mul_self_le x := by
    have hks : star x.val * x.val ≤ P (star x.val * x.val) := by
      simpa [x.map_val] using P.star_map_mul_map_le x.val
    have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg hks (star_mul_self_nonneg x.val)
    rwa [CStarRing.norm_star_mul_self] at hle

/-- Completeness of `P.ChoiEffros` as a closed subspace of the complete space $M$. -/
instance instCompleteSpace : CompleteSpace P.ChoiEffros := by
  let K : Submodule ℂ M := LinearMap.eqLocus (P.toCompletelyPositiveMap : M →ₗ[ℂ] M) LinearMap.id
  have : CompleteSpace K := (isClosed_eq P.continuous continuous_id).completeSpace_coe
  let e : P.ChoiEffros ≃ₗᵢ[ℂ] K :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ⟨x.val, x.map_val⟩, map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl, invFun := fun x ↦ ⟨x.val, x.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
  exact e.toIsometryEquiv.completeSpace

/-- **Choi–Effros Theorem**: the fixed-point space `P.ChoiEffros` with compressed multiplication
$x \cdot_P y = P(xy)$ is a unital complex C⋆-algebra. -/
instance instCStarAlgebra : CStarAlgebra P.ChoiEffros where
  norm_smul_le c x := (norm_smul c x.val).le

/-- Partial order on `P.ChoiEffros` inherited from the ambient C⋆-algebra $M$. -/
instance instPartialOrder : PartialOrder P.ChoiEffros := PartialOrder.lift val val_injective

theorem le_def {x y : P.ChoiEffros} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[grind =] theorem nonneg_iff {x : P.ChoiEffros} : 0 ≤ x ↔ 0 ≤ x.val := Iff.rfl

@[simp] theorem algebraMap_real_val (r : ℝ) :
    (algebraMap ℝ P.ChoiEffros r).val = algebraMap ℝ M r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, val_smul_real, val_one]

end ChoiEffros

/-! ### Spectral Order, Matrix Order Compatibility, and Canonical UCP Maps -/

/-- The ambient partial order on `P.ChoiEffros` coincides with the intrinsic C⋆-algebra spectral
order `CStarAlgebra.spectralOrder P.ChoiEffros`. -/
theorem partialOrder_eq_spectralOrder (P : UCPIdempotent M) :
    ChoiEffros.instPartialOrder = CStarAlgebra.spectralOrder P.ChoiEffros := by
  let poSpec : PartialOrder P.ChoiEffros := CStarAlgebra.spectralOrder P.ChoiEffros
  have sorSpec : @StarOrderedRing P.ChoiEffros _ poSpec _ :=
    CStarAlgebra.spectralOrderedRing P.ChoiEffros
  have hnonneg : ∀ z : P.ChoiEffros, 0 ≤ z.val ↔ @LE.le P.ChoiEffros poSpec.toLE 0 z := fun z ↦ by
    constructor
    · intro hz
      rcases subsingleton_or_nontrivial P.ChoiEffros with _ | _
      · rw [Subsingleton.elim z 0]
      · have hz_sa : IsSelfAdjoint z := by
          rw [IsSelfAdjoint, ChoiEffros.ext_iff, ChoiEffros.val_star]
          exact (IsSelfAdjoint.of_nonneg hz).star_eq
        let _ : PartialOrder P.ChoiEffros := poSpec
        have _ : StarOrderedRing P.ChoiEffros := sorSpec
        rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) z hz_sa]
        intro r hr
        set c : ℝ := ‖z.val‖
        have hc_nonneg : 0 ≤ c := norm_nonneg z.val
        have hz_le : z.val ≤ c • (1 : M) := by
          rw [← Algebra.algebraMap_eq_smul_one]
          exact (IsSelfAdjoint.of_nonneg hz).le_algebraMap_norm_self
        have hnorm_sub : ‖algebraMap ℝ P.ChoiEffros c - z‖ ≤ c := by
          change ‖(algebraMap ℝ P.ChoiEffros c - z).val‖ ≤ c
          rw [ChoiEffros.val_sub, ChoiEffros.algebraMap_real_val, Algebra.algebraMap_eq_smul_one]
          calc ‖c • (1 : M) - z.val‖
              ≤ ‖c • (1 : M)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg
                  (sub_le_self _ hz) (sub_nonneg.mpr hz_le)
            _ = ‖c‖ * ‖(1 : M)‖ := norm_smul c (1 : M)
            _ ≤ c * 1 := by
                rw [Real.norm_of_nonneg hc_nonneg]
                exact mul_le_mul_of_nonneg_left CStarRing.norm_one_le hc_nonneg
            _ = c := mul_one c
        have hmem : c - r ∈ spectrum ℝ (algebraMap ℝ P.ChoiEffros c - z) := by
          rw [spectrum.mem_iff, map_sub,
            show algebraMap ℝ P.ChoiEffros c - algebraMap ℝ P.ChoiEffros r -
                (algebraMap ℝ P.ChoiEffros c - z) = -(algebraMap ℝ P.ChoiEffros r - z) by abel,
            IsUnit.neg_iff]
          exact spectrum.mem_iff.mp hr
        have hbound : ‖c - r‖ ≤ c := (spectrum.norm_le_norm_of_mem hmem).trans hnorm_sub
        rw [Real.norm_eq_abs] at hbound
        linarith [(abs_le.mp hbound).2]
    · intro hz
      let _ : PartialOrder P.ChoiEffros := poSpec
      have _ : StarOrderedRing P.ChoiEffros := sorSpec
      rw [StarOrderedRing.nonneg_iff] at hz
      refine AddSubmonoid.closure_induction (motive := fun w _ ↦ 0 ≤ w.val)
        (fun w hw ↦ ?_) (by rw [ChoiEffros.val_zero])
        (fun _ _ _ _ hu hv ↦ by rw [ChoiEffros.val_add]; exact add_nonneg hu hv) hz
      rcases hw with ⟨y, rfl⟩
      rw [ChoiEffros.val_mul, ChoiEffros.val_star]
      simpa using OrderHomClass.mono P (star_mul_self_nonneg y.val)
  ext x y
  change x.val ≤ y.val ↔ @LE.le P.ChoiEffros poSpec.toLE x y
  have h1 : x.val ≤ y.val ↔ 0 ≤ (y - x).val := by rw [ChoiEffros.val_sub, sub_nonneg]
  have h2 : @LE.le P.ChoiEffros poSpec.toLE x y ↔ @LE.le P.ChoiEffros poSpec.toLE 0 (y - x) := by
    let _ : PartialOrder P.ChoiEffros := poSpec
    have _ : StarOrderedRing P.ChoiEffros := sorSpec
    exact sub_nonneg.symm
  exact h1.trans ((hnonneg (y - x)).trans h2.symm)

namespace ChoiEffros

/-- `StarOrderedRing` structure on `P.ChoiEffros`, matching its spectral order. -/
instance instStarOrderedRing {P : UCPIdempotent M} : StarOrderedRing P.ChoiEffros := by
  rw [P.partialOrder_eq_spectralOrder]; exact CStarAlgebra.spectralOrderedRing P.ChoiEffros

end ChoiEffros

/-- The complex-linear inclusion `P.ChoiEffros →ₗ[ℂ] M` sending a fixed point to its ambient
value. -/
def choiEffrosSubtypeLinear (P : UCPIdempotent M) : P.ChoiEffros →ₗ[ℂ] M where
  toFun := ChoiEffros.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem choiEffrosSubtypeLinear_def (P : UCPIdempotent M) :
    (P.choiEffrosSubtypeLinear : P.ChoiEffros → M) = ChoiEffros.val := by rfl

@[simp, grind =] theorem choiEffrosSubtypeLinear_apply (P : UCPIdempotent M) (x : P.ChoiEffros) :
    P.choiEffrosSubtypeLinear x = x.val := by rfl

/-- Entrywise `⋆`-algebra isomorphism between matrices over `P.ChoiEffros` and the Choi–Effros
C⋆-algebra of the matrix-amplified idempotent `P.cstarMatrixMap n`. -/
def cstarMatrixChoiEffrosEquiv (P : UCPIdempotent M) (n : Type*) [Fintype n] [DecidableEq n] :
    CStarMatrix n n P.ChoiEffros ≃⋆ₐ[ℂ] (P.cstarMatrixMap n).ChoiEffros where
  toFun X := ⟨X.map P.choiEffrosSubtypeLinear, by
    ext i j; rw [cstarMatrixMap_entry]; exact (X i j).map_val⟩
  invFun Y := CStarMatrix.ofMatrix fun i j ↦
    ⟨Y.val i j, by
      have h := congr_arg (fun Z : CStarMatrix n n M ↦ Z i j) Y.map_val
      rwa [cstarMatrixMap_entry] at h⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' X Y := by
    ext i j
    simp only [ChoiEffros.val_mul, cstarMatrixMap_entry, CStarMatrix.map_apply,
      CStarMatrix.mul_apply, map_sum]
    rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

@[simp, grind =] theorem val_cstarMatrixChoiEffrosEquiv_apply (P : UCPIdempotent M) {n : Type*}
    [Fintype n] [DecidableEq n] (X : CStarMatrix n n P.ChoiEffros) :
    (P.cstarMatrixChoiEffrosEquiv n X).val = X.map P.choiEffrosSubtypeLinear := by rfl

@[simp, grind =] theorem cstarMatrixChoiEffrosEquiv_symm_apply (P : UCPIdempotent M) {n : Type*}
    [Fintype n] [DecidableEq n] (Y : (P.cstarMatrixMap n).ChoiEffros) (i j : n) :
    ((P.cstarMatrixChoiEffrosEquiv n).symm Y i j).val = Y.val i j := by rfl

/-- **Matrix order compatibility** over any finite index type `n`: a matrix in
`CStarMatrix n n P.ChoiEffros` is positive if and only if its entrywise image in
`CStarMatrix n n M` is positive. -/
theorem cstarMatrix_nonneg_iff_fintype (P : UCPIdempotent M) {n : Type*} [Fintype n]
    (X : CStarMatrix n n P.ChoiEffros) :
    0 ≤ X ↔ 0 ≤ X.map P.choiEffrosSubtypeLinear := by
  classical
  have heq := (NonUnitalStarAlgHom.map_le_map_iff (P.cstarMatrixChoiEffrosEquiv n)
    (P.cstarMatrixChoiEffrosEquiv n).injective (x := 0) (y := X)).symm
  rw [map_zero] at heq
  exact heq.trans ChoiEffros.nonneg_iff

/-- **Matrix order compatibility**: for every $k \in \mathbb{N}$ and every
$X \in M_k(P.\mathrm{ChoiEffros})$, $0 \le X$ in `CStarMatrix (Fin k) (Fin k) P.ChoiEffros` if and
only if $0 \le X.\mathrm{map}(P.\mathrm{choiEffrosSubtypeLinear})$ in
`CStarMatrix (Fin k) (Fin k) M`. -/
@[simp] theorem cstarMatrix_nonneg_iff (P : UCPIdempotent M) (k : ℕ)
    (X : CStarMatrix (Fin k) (Fin k) P.ChoiEffros) :
    0 ≤ X ↔ 0 ≤ X.map P.choiEffrosSubtypeLinear :=
  P.cstarMatrix_nonneg_iff_fintype X

/-- Canonical unital completely positive inclusion `P.ChoiEffros →CP M`. -/
def choiEffrosSubtype (P : UCPIdempotent M) : P.ChoiEffros →CP M where
  toLinearMap := P.choiEffrosSubtypeLinear
  map_cstarMatrix_nonneg' k X hX := (P.cstarMatrix_nonneg_iff k X).mp hX

theorem choiEffrosSubtype_def (P : UCPIdempotent M) :
    P.choiEffrosSubtype.toLinearMap = P.choiEffrosSubtypeLinear := by rfl

@[simp, grind =] theorem choiEffrosSubtype_apply (P : UCPIdempotent M) (x : P.ChoiEffros) :
    P.choiEffrosSubtype x = x.val := by rfl

theorem choiEffrosSubtype_one (P : UCPIdempotent M) : P.choiEffrosSubtype 1 = 1 := by rfl

theorem choiEffrosSubtype_injective (P : UCPIdempotent M) :
    Function.Injective P.choiEffrosSubtype := ChoiEffros.val_injective

/-- Canonical unital completely positive projection `M →CP P.ChoiEffros` sending $x \in M$ to the
fixed point $P(x)$. -/
def choiEffrosProj (P : UCPIdempotent M) : M →CP P.ChoiEffros where
  toLinearMap :=
    { toFun := fun x ↦ ⟨P x, P.idem x⟩
      map_add' := fun x y ↦ ChoiEffros.ext (map_add P x y)
      map_smul' := fun c x ↦ ChoiEffros.ext (map_smul P c x) }
  map_cstarMatrix_nonneg' _ X hX := by
    rw [P.cstarMatrix_nonneg_iff]
    have heq : (X.map
        ({ toFun := fun x ↦ (⟨P x, P.idem x⟩ : P.ChoiEffros)
           map_add' := fun x y ↦ ChoiEffros.ext (map_add P x y)
           map_smul' := fun c x ↦ ChoiEffros.ext (map_smul P c x) } :
          M →ₗ[ℂ] P.ChoiEffros)).map P.choiEffrosSubtypeLinear =
        X.map P.toCompletelyPositiveMap := by ext; rfl
    exact heq ▸ P.toCompletelyPositiveMap.map_cstarMatrix_nonneg X hX

@[simp, grind =] theorem val_choiEffrosProj_apply (P : UCPIdempotent M) (x : M) :
    (P.choiEffrosProj x).val = P x := by rfl

@[simp] theorem choiEffrosProj_one (P : UCPIdempotent M) : P.choiEffrosProj 1 = 1 :=
  ChoiEffros.ext (map_one P)

@[simp, grind =] theorem choiEffrosProj_val (P : UCPIdempotent M) (x : P.ChoiEffros) :
    P.choiEffrosProj x.val = x :=
  ChoiEffros.ext x.map_val

theorem choiEffrosProj_choiEffrosSubtype (P : UCPIdempotent M) (x : P.ChoiEffros) :
    P.choiEffrosProj (P.choiEffrosSubtype x) = x :=
  P.choiEffrosProj_val x

theorem choiEffrosSubtype_choiEffrosProj (P : UCPIdempotent M) (x : M) :
    P.choiEffrosSubtype (P.choiEffrosProj x) = P x := by rfl

/-- If a unital `⋆`-algebra homomorphism $f \colon A \to M$ lands in the fixed-point space of $P$,
it lifts canonically to a unital `⋆`-algebra homomorphism `A →⋆ₐ[ℂ] P.ChoiEffros`. -/
def liftStarAlgHom (P : UCPIdempotent M) {A : Type*} [CStarAlgebra A] (f : A →⋆ₐ[ℂ] M)
    (hf : ∀ a : A, P (f a) = f a) : A →⋆ₐ[ℂ] P.ChoiEffros where
  toFun a := ⟨f a, hf a⟩
  map_one' := ChoiEffros.ext (map_one f)
  map_mul' a b := by ext; simp only [ChoiEffros.val_mul]; rw [← map_mul f, hf]
  map_zero' := ChoiEffros.ext (map_zero f)
  map_add' a b := ChoiEffros.ext (map_add f a b)
  commutes' c := by
    ext; change f (algebraMap ℂ A c) = (algebraMap ℂ P.ChoiEffros c).val
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one,
      ChoiEffros.val_smul, ChoiEffros.val_one]
  map_star' a := ChoiEffros.ext (map_star f a)

@[simp, grind =] theorem val_liftStarAlgHom_apply (P : UCPIdempotent M) {A : Type*}
    [CStarAlgebra A] (f : A →⋆ₐ[ℂ] M) (hf : ∀ a : A, P (f a) = f a) (a : A) :
    (P.liftStarAlgHom f hf a).val = f a := by rfl

@[simp] theorem liftStarAlgHom_injective_iff (P : UCPIdempotent M) {A : Type*} [CStarAlgebra A]
    (f : A →⋆ₐ[ℂ] M) (hf : ∀ a : A, P (f a) = f a) :
    Function.Injective (P.liftStarAlgHom f hf) ↔ Function.Injective f :=
  ⟨fun h _ _ hab ↦ h (ChoiEffros.ext hab), fun h _ _ hab ↦ h (congr_arg ChoiEffros.val hab)⟩

end Basic

section Comm
variable {M : Type*} [CommCStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  {P : UCPIdempotent M}

namespace ChoiEffros

/-- Commutative ring structure on `P.ChoiEffros` when $M$ is commutative. -/
instance instCommRing : CommRing P.ChoiEffros where
  __ := instRing
  mul_comm x y := by ext; simp [mul_comm]

/-- Commutative C⋆-algebra structure on `P.ChoiEffros` when $M$ is commutative. -/
instance instCommCStarAlgebra : CommCStarAlgebra P.ChoiEffros where

end ChoiEffros
end Comm

end UCPIdempotent

/-! ### Kadison–Choi UCP Order-Isomorphism Theorem -/

section UCPIsomorphism
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Any unital completely positive map $\varphi \colon A \to_{\mathrm{CP}} B$ admitting a unital
completely positive two-sided inverse $\psi \colon B \to_{\mathrm{CP}} A$ is multiplicative:
$\varphi(ab) = \varphi(a)\varphi(b)$ for all $a, b \in A$. -/
theorem map_mul_of_ucp_left_right_inv (φ : A →CP B) (ψ : B →CP A) (hφ1 : φ 1 = 1)
    (hψ1 : ψ 1 = 1) (hleft : ∀ a : A, ψ (φ a) = a) (hright : ∀ b : B, φ (ψ b) = b)
    (a b : A) : φ (a * b) = φ a * φ b := by
  have hsq : ∀ x : A, φ (star x * x) = star (φ x) * φ x := fun x ↦ by
    have h2 : star x * x ≤ ψ (star (φ x) * φ x) := by
      simpa [hleft x] using ψ.star_map_mul_map_le hψ1 (φ x)
    exact le_antisymm (by simpa [hright] using OrderHomClass.mono φ h2)
      (φ.star_map_mul_map_le hφ1 x)
  have hsum : ∀ x y : A,
      φ (star x * y) + φ (star y * x) = star (φ x) * φ y + star (φ y) * φ x := fun x y ↦ by
    have hxy := hsq (x + y)
    have hexpA : star (x + y) * (x + y) =
        star x * x + (star x * y + star y * x) + star y * y := by
      simp only [star_add, add_mul, mul_add]; abel
    have hexpB : star (φ (x + y)) * φ (x + y) =
        star (φ x) * φ x + (star (φ x) * φ y + star (φ y) * φ x) + star (φ y) * φ y := by
      simp only [map_add, star_add, add_mul, mul_add]; abel
    rw [hexpA, map_add, map_add, map_add, hsq x, hsq y, hexpB] at hxy
    have hcancel := congr_arg (fun z : B ↦ z - star (φ x) * φ x - star (φ y) * φ y) hxy
    abel_nf at hcancel ⊢; exact hcancel
  have hstar_mul : ∀ x y : A, φ (star x * y) = star (φ x) * φ y := fun x y ↦ by
    have h1 := hsum x y
    have h2 := hsum x (Complex.I • y)
    simp only [mul_smul_comm, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
      smul_mul_assoc, neg_mul, map_smul, map_neg] at h2
    have h3 : φ (star x * y) - φ (star y * x) = star (φ x) * φ y - star (φ y) * φ x := by
      have hmul := congr_arg (fun z : B ↦ (-Complex.I) • z) h2
      simp only [smul_add, smul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        at hmul
      rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at hmul
    have h2eq : (2 : ℂ) • (φ (star x * y) - star (φ x) * φ y) = 0 := by
      rw [two_smul]
      calc (φ (star x * y) - star (φ x) * φ y) + (φ (star x * y) - star (φ x) * φ y)
          = ((φ (star x * y) + φ (star y * x)) - (star (φ x) * φ y + star (φ y) * φ x)) +
            ((φ (star x * y) - φ (star y * x)) - (star (φ x) * φ y - star (φ y) * φ x)) := by abel
        _ = 0 := by rw [h1, h3, sub_self, sub_self, add_zero]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2eq).resolve_left two_ne_zero)
  have h := hstar_mul (star a) b
  have hstar : φ (star a) = star (φ a) := (φ.isNPositive 1).map_star Nat.one_pos a
  rwa [star_star, hstar, star_star] at h

/-- **Kadison–Choi UCP Order-Isomorphism Theorem**: if $\varphi \colon A \to_{\mathrm{CP}} B$ and
$\psi \colon B \to_{\mathrm{CP}} A$ are mutually inverse unital completely positive maps between
unital C⋆-algebras, then $\varphi$ upgrades to a `⋆`-algebra isomorphism `A ≃⋆ₐ[ℂ] B`. -/
def starAlgEquivOfUCPBijective (φ : A →CP B) (ψ : B →CP A) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1)
    (hleft : ∀ a : A, ψ (φ a) = a) (hright : ∀ b : B, φ (ψ b) = b) : A ≃⋆ₐ[ℂ] B where
  toFun := φ
  invFun := ψ
  left_inv := hleft
  right_inv := hright
  map_mul' := map_mul_of_ucp_left_right_inv φ ψ hφ1 hψ1 hleft hright
  map_add' := map_add φ
  map_smul' := map_smul φ
  map_star' := (φ.isNPositive 1).map_star Nat.one_pos

@[simp, grind =] theorem starAlgEquivOfUCPBijective_apply (φ : A →CP B) (ψ : B →CP A)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (hleft : ∀ a : A, ψ (φ a) = a)
    (hright : ∀ b : B, φ (ψ b) = b) (a : A) :
    starAlgEquivOfUCPBijective φ ψ hφ1 hψ1 hleft hright a = φ a := by rfl

@[simp, grind =] theorem starAlgEquivOfUCPBijective_symm_apply (φ : A →CP B) (ψ : B →CP A)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (hleft : ∀ a : A, ψ (φ a) = a)
    (hright : ∀ b : B, φ (ψ b) = b) (b : B) :
    (starAlgEquivOfUCPBijective φ ψ hφ1 hψ1 hleft hright).symm b = ψ b := by rfl
end UCPIsomorphism

/-! ### Noncommutative Separating Witness on `CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ` -/

section Witness

private def entryZeroZeroCP : CStarMatrix (Fin 2) (Fin 2) ℂ →CP ℂ where
  toLinearMap := { toFun := fun A ↦ A 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_cstarMatrix_nonneg' k X hX := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    have hblock := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff X).mpr hX
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hblock
    let w : Fin k × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then v p.1 else 0
    refine (hblock w).trans_eq ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, Fintype.sum_prod_type]

/-- Unital completely positive idempotent $P(A, z) = (A, A_{00})$ on the product C⋆-algebra
$M_2(\mathbb{C}) \times \mathbb{C}$, projecting onto the graph of the $(0, 0)$ vector state. -/
def stateGraphIdempotent : UCPIdempotent (CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ) where
  toCompletelyPositiveMap :=
    { toLinearMap :=
        { toFun := fun p ↦ (p.1, p.1 0 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_cstarMatrix_nonneg' := fun _ X hX ↦ by
        let fstHom := NonUnitalStarAlgHom.fst ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ
        let inlHom := NonUnitalStarAlgHom.inl ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ
        let inrHom := NonUnitalStarAlgHom.inr ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ
        have hX1 : 0 ≤ X.map fstHom := map_nonneg (CStarMatrix.mapₙₐ fstHom) hX
        have hX00 : 0 ≤ (X.map fstHom).map entryZeroZeroCP :=
          entryZeroZeroCP.map_cstarMatrix_nonneg (X.map fstHom) hX1
        refine (add_nonneg (map_nonneg (CStarMatrix.mapₙₐ inlHom) hX1)
          (map_nonneg (CStarMatrix.mapₙₐ inrHom) hX00)).trans_eq ?_
        ext i j <;> simp [fstHom, inlHom, inrHom, entryZeroZeroCP]; rfl }
  map_one' := Prod.ext rfl (by change (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 = 1; simp)
  idem' _ := rfl

@[simp, grind =] theorem stateGraphIdempotent_apply (p : CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ) :
    stateGraphIdempotent p = (p.1, p.1 0 0) := by rfl

/-- Off-diagonal swap fixed point $\left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix},
0\right)$ in `stateGraphIdempotent.ChoiEffros`. -/
def stateGraphSwap : stateGraphIdempotent.ChoiEffros where
  val := (CStarMatrix.twoByTwo 0 1 1 0, 0)
  map_val := Prod.ext rfl (by simp)

@[simp, grind =] theorem val_stateGraphSwap :
    stateGraphSwap.val = (CStarMatrix.twoByTwo 0 1 1 0, 0) := by rfl

/-- The Choi–Effros square of `stateGraphSwap` is the multiplicative unit `(1, 1)`, whereas its
ambient square in $M_2(\mathbb{C}) \times \mathbb{C}$ is `(1, 0)`; in particular, Choi–Effros
multiplication strictly differs from ambient multiplication. -/
theorem stateGraphIdempotent_mul_ne_ambient_mul :
    stateGraphSwap * stateGraphSwap = 1 ∧
      stateGraphSwap.val * stateGraphSwap.val = (1, 0) ∧
      (stateGraphSwap * stateGraphSwap).val ≠ stateGraphSwap.val * stateGraphSwap.val := by
  have hmat : (CStarMatrix.twoByTwo (0 : ℂ) 1 1 0) * CStarMatrix.twoByTwo 0 1 1 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two]
  have hamb : stateGraphSwap.val * stateGraphSwap.val = (1, 0) := by
    rw [val_stateGraphSwap, Prod.mk_mul_mk, hmat, mul_zero]
  have hce : stateGraphSwap * stateGraphSwap = 1 := by
    apply UCPIdempotent.ChoiEffros.ext
    rw [UCPIdempotent.ChoiEffros.val_mul, hamb, stateGraphIdempotent_apply,
      UCPIdempotent.ChoiEffros.val_one]
    exact Prod.ext rfl (by simp)
  refine ⟨hce, hamb, ?_⟩
  rw [hce, hamb, UCPIdempotent.ChoiEffros.val_one]
  exact fun h ↦ one_ne_zero (congr_arg Prod.snd h)

/-- Canonical `⋆`-algebra isomorphism `stateGraphIdempotent.ChoiEffros ≃⋆ₐ[ℂ] M₂(ℂ)` obtained from
the Kadison–Choi UCP order-isomorphism theorem. -/
def stateGraphIdempotentChoiEffrosEquiv :
    stateGraphIdempotent.ChoiEffros ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  let fstCP : CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CompletelyPositiveMap.ofClass
      (NonUnitalStarAlgHom.fst ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ)
  let inlCP : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ :=
    CompletelyPositiveMap.ofClass
      (NonUnitalStarAlgHom.inl ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ)
  let φ : stateGraphIdempotent.ChoiEffros →CP CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toLinearMap := fstCP.toLinearMap.comp stateGraphIdempotent.choiEffrosSubtypeLinear
      map_cstarMatrix_nonneg' := fun _ X hX ↦ by
        have h1 := stateGraphIdempotent.choiEffrosSubtype.map_cstarMatrix_nonneg X hX
        have heq : X.map (fstCP.toLinearMap.comp stateGraphIdempotent.choiEffrosSubtypeLinear) =
            (X.map stateGraphIdempotent.choiEffrosSubtype).map fstCP := by ext; rfl
        exact heq ▸ fstCP.map_cstarMatrix_nonneg _ h1 }
  let ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP stateGraphIdempotent.ChoiEffros :=
    { toLinearMap := stateGraphIdempotent.choiEffrosProj.toLinearMap.comp inlCP.toLinearMap
      map_cstarMatrix_nonneg' := fun _ X hX ↦ by
        have h1 := inlCP.map_cstarMatrix_nonneg X hX
        have heq :
            X.map (stateGraphIdempotent.choiEffrosProj.toLinearMap.comp inlCP.toLinearMap) =
              (X.map inlCP).map stateGraphIdempotent.choiEffrosProj := by ext <;> rfl
        exact heq ▸ stateGraphIdempotent.choiEffrosProj.map_cstarMatrix_nonneg _ h1 }
  starAlgEquivOfUCPBijective φ ψ rfl
    (UCPIdempotent.ChoiEffros.ext
      (Prod.ext rfl (by change (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 = 1; simp)))
    (fun x ↦ UCPIdempotent.ChoiEffros.ext <| by
      have hx := congr_arg Prod.snd x.map_val
      change (x.val.1, x.val.1 0 0) = x.val; exact Prod.ext rfl hx)
    (fun _ ↦ rfl)

@[simp, grind =]
theorem stateGraphIdempotentChoiEffrosEquiv_apply (x : stateGraphIdempotent.ChoiEffros) :
    stateGraphIdempotentChoiEffrosEquiv x = x.val.1 := by rfl

end Witness

end CompletelyPositiveMap
end
