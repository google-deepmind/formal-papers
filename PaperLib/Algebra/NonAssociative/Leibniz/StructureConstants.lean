module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.Leibniz.LeftCompatBiderivation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bilinear Right Leibniz Carriers, Structure Constants, and Linear Systems

Canonical bilinear right Leibniz algebra carriers on `LinearMap.BilinLie`, structure-constant
tables on `ι → R`, homogeneous linear-system matrices for derivations, right-slot antiderivations,
and left-compatible biderivations with explicit kernel equivalences and dimension formulas, and
parametric matrix-to-map equivalences for concrete basis calculations.

## Main declarations

- `LinearMap.IsRightLeibnizBilin`, `LinearMap.isRightLeibnizBilin_iff`,
  `LinearMap.BilinLie.instRightLeibnizRing`, `LinearMap.BilinLie.instRightLeibnizAlgebra`,
  `LinearMap.BilinLie.basis`, `LinearMap.BilinLie.basis_apply`,
  `LinearMap.BilinLie.basis_repr_apply`, `LinearMap.BilinLie.finrank_eq`.
- `LinearMap.rightLeibnizTableBracket`, `LinearMap.rightLeibnizTableBracket_apply`,
  `LinearMap.rightLeibnizTableBracket_single_single`,
  `LinearMap.isRightLeibnizBilin_tableBracket_iff`.
- `RightLeibnizAlgebra.structureConstant`, `RightLeibnizAlgebra.structureConstant_tableBracket`,
  `RightLeibnizAlgebra.derivationSystemMatrix`,
  `RightLeibnizAlgebra.rightSlotAntiDerivationSystemMatrix`,
  `RightLeibnizAlgebra.leftCompatBiderivationCompatMatrix`,
  `RightLeibnizAlgebra.leftCompatBiderivationSystemMatrix`.
- `RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix`,
  `RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix`,
  `RightLeibnizAlgebra.leftCompatBiderivation_compat_iff_toMatrix`.
- `RightLeibnizAlgebra.derivationEquivKer`,
  `RightLeibnizAlgebra.rightSlotAntiDerivationEquivKer`,
  `RightLeibnizAlgebra.leftCompatBiderivationEquivKer`,
  `RightLeibnizAlgebra.finrank_derivation_eq_sub_rank`,
  `RightLeibnizAlgebra.finrank_rightSlotAntiDerivation_eq_sub_rank`,
  `RightLeibnizAlgebra.finrank_leftCompatBiderivation_eq_sub_rank`.
- `RightLeibnizDerivation.equivFunOfMatrix`,
  `RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix`,
  `RightLeibnizLeftCompatBiderivation.equivFunOfMatrix`.

## References

* Ahmed Zahari Abdou, Bouzid Mosbahi, *Computational Methods for Biderivations of 4-dimensional
  nilpotent complex leibniz algebras*, arXiv:2501.10887 (2025) (source licensed under CC BY
  4.0).
-/

public section

universe u v

/-! ### Bilinear right Leibniz carriers and structure-constant tables -/

namespace LinearMap

section BilinRightLeibniz

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Mixin predicate recording that an `R`-bilinear bracket satisfies the right Leibniz identity. -/
class IsRightLeibnizBilin (br : L →ₗ[R] L →ₗ[R] L) : Prop where
  /-- The right Leibniz identity for `br`. -/
  leibniz : ∀ x y z : L, br x (br y z) = br (br x y) z - br (br x z) y

/-- Equivalence characterization of `LinearMap.IsRightLeibnizBilin`. -/
@[simp, grind =] theorem isRightLeibnizBilin_iff {br : L →ₗ[R] L →ₗ[R] L} :
    IsRightLeibnizBilin br ↔ ∀ x y z : L, br x (br y z) = br (br x y) z - br (br x z) y :=
  ⟨fun h ↦ h.leibniz, fun h ↦ ⟨h⟩⟩

/-- Right Leibniz ring structure on `LinearMap.BilinLie br` when `br` satisfies
`IsRightLeibnizBilin br`. -/
instance BilinLie.instRightLeibnizRing (br : L →ₗ[R] L →ₗ[R] L)
    [IsRightLeibnizBilin br] : RightLeibnizRing (BilinLie br) where
  add_lie _ _ _ := by ext; simp
  lie_add _ _ _ := by ext; simp
  lie_leibniz x y z := by
    ext
    simp only [BilinLie.lie_val, BilinLie.sub_val]
    exact IsRightLeibnizBilin.leibniz x.val y.val z.val

/-- Right Leibniz algebra structure on `LinearMap.BilinLie br` when `br` satisfies
`IsRightLeibnizBilin br`. -/
instance BilinLie.instRightLeibnizAlgebra (br : L →ₗ[R] L →ₗ[R] L)
    [IsRightLeibnizBilin br] : RightLeibnizAlgebra R (BilinLie br) where
  smul_lie _ _ _ := by ext; simp
  lie_smul _ _ _ := by ext; simp

/-- Transports an `R`-basis of `L` to an `R`-basis of `LinearMap.BilinLie br`. -/
@[expose] noncomputable def BilinLie.basis {ι : Type*} (br : L →ₗ[R] L →ₗ[R] L)
    (b : Module.Basis ι R L) : Module.Basis ι R (BilinLie br) :=
  b.map (toBilinLie br)

@[simp] theorem BilinLie.basis_apply {ι : Type*} (br : L →ₗ[R] L →ₗ[R] L)
    (b : Module.Basis ι R L) (i : ι) :
    BilinLie.basis br b i = toBilinLie br (b i) := by
  simp [BilinLie.basis]

@[simp] theorem BilinLie.basis_repr_apply {ι : Type*} (br : L →ₗ[R] L →ₗ[R] L)
    (b : Module.Basis ι R L) (x : BilinLie br) (i : ι) :
    (BilinLie.basis br b).repr x i = b.repr x.val i := by
  simp [BilinLie.basis, Module.Basis.map_repr]
  rfl

/-- Dimension preservation under `LinearMap.BilinLie`. -/
theorem BilinLie.finrank_eq {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (br : M →ₗ[K] M →ₗ[K] M) :
    Module.finrank K (BilinLie br) = Module.finrank K M :=
  (ofBilinLie br).finrank_eq

end BilinRightLeibniz

section TableBracket

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The `R`-bilinear bracket on `ι → R` induced by a structure-constant tensor `γ i j k`. -/
@[expose] def rightLeibnizTableBracket (γ : ι → ι → ι → R) :
    (ι → R) →ₗ[R] (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.mk₂ R (fun x y s ↦ ∑ i, ∑ j, x i * y j * γ i j s)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc, Finset.mul_sum])

@[grind =] theorem rightLeibnizTableBracket_apply (γ : ι → ι → ι → R) (x y : ι → R)
    (s : ι) :
    rightLeibnizTableBracket γ x y s = ∑ i, ∑ j, x i * y j * γ i j s := rfl

@[simp, grind =] theorem rightLeibnizTableBracket_single_single [DecidableEq ι]
    (γ : ι → ι → ι → R) (i j s : ι) :
    rightLeibnizTableBracket γ (Pi.single i 1) (Pi.single j 1) s = γ i j s := by
  simp [rightLeibnizTableBracket_apply, Pi.single_apply, ite_mul]

/-- Characterization of the right Leibniz identity for a structure-constant table `γ` by finite
triple contraction identities on basis elements. -/
theorem isRightLeibnizBilin_tableBracket_iff (γ : ι → ι → ι → R) :
    IsRightLeibnizBilin (rightLeibnizTableBracket γ) ↔
      ∀ i j k s : ι,
        ∑ m, γ j k m * γ i m s = ∑ m, γ i j m * γ m k s - ∑ m, γ i k m * γ m j s := by
  classical
  refine ⟨fun ⟨h⟩ i j k s ↦ ?_, fun h ↦ ⟨fun x y z ↦ funext fun s ↦ ?_⟩⟩
  · have hs := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) s
    simp only [rightLeibnizTableBracket_apply, Pi.sub_apply] at hs
    simpa [Pi.single_apply, ite_mul, mul_comm] using hs
  · have expand :
        rightLeibnizTableBracket γ x (rightLeibnizTableBracket γ y z) s =
          ∑ i, ∑ j, ∑ k, x i * y j * z k * (∑ m, γ j k m * γ i m s) := by
      simp only [rightLeibnizTableBracket_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have expandL :
        rightLeibnizTableBracket γ (rightLeibnizTableBracket γ x y) z s =
          ∑ i, ∑ j, ∑ k, x i * y j * z k * (∑ m, γ i j m * γ m k s) := by
      simp only [rightLeibnizTableBracket_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ f : ι → ι → ι → ι → R,
          (∑ k, ∑ m, ∑ i, ∑ j, f k m i j) = ∑ i, ∑ j, ∑ k, ∑ m, f k m i j := by
        intro f
        have h1 : ∀ k : ι,
            (∑ m, ∑ i, ∑ j, f k m i j) = ∑ i, ∑ j, ∑ m, f k m i j := fun k ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have expandR :
        rightLeibnizTableBracket γ (rightLeibnizTableBracket γ x z) y s =
          ∑ i, ∑ j, ∑ k, x i * y j * z k * (∑ m, γ i k m * γ m j s) := by
      simp only [rightLeibnizTableBracket_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ f : ι → ι → ι → ι → R,
          (∑ j, ∑ m, ∑ i, ∑ k, f j m i k) = ∑ i, ∑ j, ∑ k, ∑ m, f j m i k := by
        intro f
        have h1 : ∀ j : ι,
            (∑ m, ∑ i, ∑ k, f j m i k) = ∑ i, ∑ k, ∑ m, f j m i k := fun j ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [Pi.sub_apply, expand, expandL, expandR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h i j k s, mul_sub]

end TableBracket

end LinearMap

/-! ### Basis structure constants and linear systems -/

namespace RightLeibnizAlgebra

section StructureConstants

variable {R : Type u} {A : Type v} {ι : Type*} [CommRing R] [RightLeibnizRing A]
  [RightLeibnizAlgebra R A] (b : Module.Basis ι R A)

/-- Structure constants `γ^k_{ij}` of `A` with respect to basis `b`, defined by
`⁅b i, b j⁆ = ∑ k, structureConstant b i j k • b k`. -/
@[expose] noncomputable def structureConstant (i j k : ι) : R := b.repr ⁅b i, b j⁆ k

/-- Definitional expansion of `structureConstant`. -/
theorem structureConstant_def (i j k : ι) :
    structureConstant b i j k = b.repr ⁅b i, b j⁆ k := rfl

@[simp] theorem structureConstant_tableBracket [Fintype ι] {γ : ι → ι → ι → R}
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (i j k : ι) :
    structureConstant
      (LinearMap.BilinLie.basis (LinearMap.rightLeibnizTableBracket γ) (Pi.basisFun R ι))
      i j k = γ i j k := by
  classical
  simp only [structureConstant, LinearMap.BilinLie.basis_apply, LinearMap.BilinLie.basis_repr_apply]
  change (Pi.basisFun R ι).repr
    ((LinearMap.rightLeibnizTableBracket γ (Pi.basisFun R ι i) (Pi.basisFun R ι j))) k = γ i j k
  simp [Pi.basisFun_repr, Pi.basisFun_apply]

private lemma basis_bilin_ext_iff {f g : A →ₗ[R] A →ₗ[R] A} :
    (∀ x y : A, f x y = g x y) ↔ ∀ i j : ι, f (b i) (b j) = g (b i) (b j) := by
  refine ⟨fun h i j ↦ h (b i) (b j), fun h x y ↦ ?_⟩
  have hfg : f = g := b.ext fun i ↦ b.ext fun j ↦ h i j
  rw [hfg]

private lemma bilin_eq_iff_repr (lhs rhs : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y : A, lhs x y = rhs x y) ↔ ∀ i j t : ι, b.repr (lhs (b i) (b j)) t =
      b.repr (rhs (b i) (b j)) t := by
  rw [basis_bilin_ext_iff b]
  refine ⟨fun h i j t ↦ congrArg (fun z : A ↦ b.repr z t) (h i j),
    fun h i j ↦ b.repr.injective (Finsupp.ext fun t ↦ h i j t)⟩

end StructureConstants

private lemma sum_ite_first {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (c : ι) (g : ι → R) (M : Matrix ι ι R) :
    (∑ p : ι, ∑ q : ι, (if c = p then g q else 0) * M p q) = ∑ k, g k * M c k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma sum_ite_second {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (c : ι) (g : ι → R) (M : Matrix ι ι R) :
    (∑ p : ι, ∑ q : ι, (if c = q then g p else 0) * M p q) = ∑ k, M k c * g k :=
  Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma finset_sum_lie {A ι : Type*} [RightLeibnizRing A]
    (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, RightLeibnizRing.add_lie, ih]

private lemma finset_lie_sum {A ι : Type*} [RightLeibnizRing A]
    (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, RightLeibnizRing.lie_add, ih]

private lemma finsupp_finset_sum_apply {α ι' M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → ι' →₀ M) (t : ι') :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

section MatrixSystems

variable {R : Type u} {A : Type v} {ι : Type*} [CommRing R] [RightLeibnizRing A]
  [RightLeibnizAlgebra R A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)

/-- Matrix of the homogeneous linear system defining derivations in basis `b`. -/
@[expose] noncomputable def derivationSystemMatrix : Matrix (ι × ι × ι) (ι × ι) R :=
  Matrix.of fun ijt pq ↦
    (if ijt.2.2 = pq.1 then structureConstant b ijt.1 ijt.2.1 pq.2 else 0) -
    (if ijt.1 = pq.2 then structureConstant b pq.1 ijt.2.1 ijt.2.2 else 0) -
    (if ijt.2.1 = pq.2 then structureConstant b ijt.1 pq.1 ijt.2.2 else 0)

/-- Matrix of the homogeneous linear system defining right-slot antiderivations in basis `b`. -/
@[expose] noncomputable def rightSlotAntiDerivationSystemMatrix :
    Matrix (ι × ι × ι) (ι × ι) R :=
  Matrix.of fun ijt pq ↦
    (if ijt.2.2 = pq.1 then structureConstant b ijt.1 ijt.2.1 pq.2 else 0) -
    (if ijt.2.1 = pq.2 then structureConstant b ijt.1 pq.1 ijt.2.2 else 0) +
    (if ijt.1 = pq.2 then structureConstant b ijt.2.1 pq.1 ijt.2.2 else 0)

/-- Matrix of the compatibility equations `⁅d(b_i), b_j⁆ = ⁅D(b_i), b_j⁆` in basis `b`. -/
@[expose] noncomputable def leftCompatBiderivationCompatMatrix :
    Matrix (ι × ι × ι) ((ι × ι) ⊕ (ι × ι)) R :=
  Matrix.of fun ijt pq ↦
    match pq with
    | Sum.inl (p, q) => if ijt.1 = q then structureConstant b p ijt.2.1 ijt.2.2 else 0
    | Sum.inr (p, q) => -(if ijt.1 = q then structureConstant b p ijt.2.1 ijt.2.2 else 0)

/-- Combined homogeneous linear-system matrix for left-compatible biderivations in basis `b`. -/
@[expose] noncomputable def leftCompatBiderivationSystemMatrix :
    Matrix ((ι × ι × ι) ⊕ (ι × ι × ι) ⊕ (ι × ι × ι)) ((ι × ι) ⊕ (ι × ι)) R :=
  Matrix.of fun row pq ↦
    match row, pq with
    | Sum.inl ijt, Sum.inl pq => derivationSystemMatrix b ijt pq
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl _), Sum.inl _ => 0
    | Sum.inr (Sum.inl ijt), Sum.inr pq => rightSlotAntiDerivationSystemMatrix b ijt pq
    | Sum.inr (Sum.inr ijt), pq => leftCompatBiderivationCompatMatrix b ijt pq

@[simp] theorem derivationSystemMatrix_mulVec (M : Matrix ι ι R) (i j t : ι) :
    ((derivationSystemMatrix b).mulVec (fun pq : ι × ι ↦ M pq.1 pq.2)) (i, j, t) =
      ∑ k, structureConstant b i j k * M t k -
        (∑ k, M k i * structureConstant b k j t + ∑ k, M k j * structureConstant b i k t) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix,
    Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  rw [sum_ite_first t (structureConstant b i j) M,
    sum_ite_second i (fun p ↦ structureConstant b p j t) M,
    sum_ite_second j (fun p ↦ structureConstant b i p t) M]
  abel

@[simp] theorem rightSlotAntiDerivationSystemMatrix_mulVec (M : Matrix ι ι R) (i j t : ι) :
    ((rightSlotAntiDerivationSystemMatrix b).mulVec
        (fun pq : ι × ι ↦ M pq.1 pq.2)) (i, j, t) =
      ∑ k, structureConstant b i j k * M t k -
        (∑ k, M k j * structureConstant b i k t - ∑ k, M k i * structureConstant b j k t) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    rightSlotAntiDerivationSystemMatrix, Matrix.of_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ite_first t (structureConstant b i j) M,
    sum_ite_second j (fun p ↦ structureConstant b i p t) M,
    sum_ite_second i (fun p ↦ structureConstant b j p t) M]
  abel

@[simp] theorem leftCompatBiderivationCompatMatrix_mulVec (M₁ M₂ : Matrix ι ι R) (i j t : ι) :
    ((leftCompatBiderivationCompatMatrix b).mulVec
        (Sum.elim (fun pq : ι × ι ↦ M₁ pq.1 pq.2) (fun pq : ι × ι ↦ M₂ pq.1 pq.2)))
        (i, j, t) =
      ∑ k, M₁ k i * structureConstant b k j t - ∑ k, M₂ k i * structureConstant b k j t := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    leftCompatBiderivationCompatMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [sum_ite_second i (fun p ↦ structureConstant b p j t) M₁,
    sum_ite_second i (fun p ↦ structureConstant b p j t) M₂]

private lemma repr_apply_linearMap (f : A →ₗ[R] A) (x : A) (t : ι) :
    b.repr (f x) t = ∑ k, b.repr x k * LinearMap.toMatrix b b f t k := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, finsupp_finset_sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, LinearMap.toMatrix_apply]

private lemma repr_lie_left_apply (f : A →ₗ[R] A) (i j t : ι) :
    b.repr ⁅f (b i), b j⁆ t =
      ∑ k, LinearMap.toMatrix b b f k i * structureConstant b k j t := by
  conv_lhs => rw [← b.sum_repr (f (b i)), finset_sum_lie]
  simp only [RightLeibnizAlgebra.smul_lie, map_sum, map_smul, finsupp_finset_sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply, structureConstant]

private lemma repr_lie_right_apply (f : A →ₗ[R] A) (i j t : ι) :
    b.repr ⁅b i, f (b j)⁆ t =
      ∑ k, LinearMap.toMatrix b b f k j * structureConstant b i k t := by
  conv_lhs => rw [← b.sum_repr (f (b j)), finset_lie_sum]
  simp only [RightLeibnizAlgebra.lie_smul, map_sum, map_smul, finsupp_finset_sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply, structureConstant]

/-- Linear-system and structure-constant characterization of right Leibniz derivations in basis
`b`. -/
theorem mem_derivationSubmodule_iff_toMatrix (f : A →ₗ[R] A) :
    f ∈ RightLeibnizDerivation.derivationSubmodule R A ↔
      ∀ i j t : ι, ∑ k, structureConstant b i j k * LinearMap.toMatrix b b f t k =
        ∑ k, (LinearMap.toMatrix b b f k i * structureConstant b k j t +
          LinearMap.toMatrix b b f k j * structureConstant b i k t) := by
  let lhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ f ⁅x, y⁆)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ ⁅f x, y⁆ + ⁅x, f y⁆)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add])
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add])
  change (∀ x y : A, lhs x y = rhs x y) ↔ _
  rw [bilin_eq_iff_repr b lhs rhs]
  simp [lhs, rhs, repr_apply_linearMap, repr_lie_left_apply, repr_lie_right_apply,
    structureConstant, Finset.sum_add_distrib]

/-- Linear-system and structure-constant characterization of right-slot antiderivations in
basis `b`. -/
theorem mem_rightSlotAntiDerivationSubmodule_iff_toMatrix (f : A →ₗ[R] A) :
    f ∈ RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule R A ↔
      ∀ i j t : ι, ∑ k, structureConstant b i j k * LinearMap.toMatrix b b f t k =
        ∑ k, (LinearMap.toMatrix b b f k j * structureConstant b i k t -
          LinearMap.toMatrix b b f k i * structureConstant b j k t) := by
  let lhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ f ⁅x, y⁆)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ ⁅x, f y⁆ - ⁅y, f x⁆)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
  change (∀ x y : A, lhs x y = rhs x y) ↔ _
  rw [bilin_eq_iff_repr b lhs rhs]
  simp [lhs, rhs, repr_apply_linearMap, repr_lie_right_apply, structureConstant,
    Finset.sum_sub_distrib]

/-- Structure-constant characterization of the left-compatible biderivation compatibility
condition `⁅f x, y⁆ = ⁅g x, y⁆` in basis `b`. -/
theorem leftCompatBiderivation_compat_iff_toMatrix (f g : A →ₗ[R] A) :
    (∀ x y : A, ⁅f x, y⁆ = ⁅g x, y⁆) ↔
      ∀ i j t : ι, ∑ k, LinearMap.toMatrix b b f k i * structureConstant b k j t =
        ∑ k, LinearMap.toMatrix b b g k i * structureConstant b k j t := by
  let lhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ ⁅f x, y⁆)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦ ⁅g x, y⁆)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change (∀ x y : A, lhs x y = rhs x y) ↔ _
  rw [bilin_eq_iff_repr b lhs rhs]
  simp [lhs, rhs, repr_lie_left_apply]

private noncomputable def matVecEquiv : (A →ₗ[R] A) ≃ₗ[R] (ι × ι → R) :=
  (LinearMap.toMatrix b b).trans
    { toFun := fun M pq ↦ M pq.1 pq.2
      invFun := fun v ↦ Matrix.of fun p q ↦ v (p, q)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma matVecEquiv_apply (f : A →ₗ[R] A) :
    matVecEquiv b f = fun pq : ι × ι ↦ LinearMap.toMatrix b b f pq.1 pq.2 := rfl

private noncomputable def equivSubmoduleKer {E : Type*} [AddCommGroup E] [Module R E]
    {α β : Type*} [Fintype β]
    (eLin : E ≃ₗ[R] (β → R)) (S : Submodule R E) (mat : Matrix α β R)
    (hmem : ∀ f : E, f ∈ S ↔ eLin f ∈ LinearMap.ker mat.mulVecLin) :
    S ≃ₗ[R] LinearMap.ker mat.mulVecLin where
  toFun f := ⟨eLin f.val, (hmem f.val).mp f.property⟩
  invFun v := ⟨eLin.symm v.val, (hmem (eLin.symm v.val)).mpr (by simp)⟩
  left_inv f := Subtype.ext (eLin.symm_apply_apply f.val)
  right_inv v := Subtype.ext (eLin.apply_symm_apply v.val)
  map_add' f g := Subtype.ext (map_add eLin f.val g.val)
  map_smul' r f := Subtype.ext (map_smul eLin r f.val)

/-- Canonical `R`-linear equivalence identifying `RightLeibnizDerivation R A` with
`LinearMap.ker (derivationSystemMatrix b).mulVecLin`. -/
noncomputable def derivationEquivKer :
    RightLeibnizDerivation R A ≃ₗ[R] LinearMap.ker (derivationSystemMatrix b).mulVecLin :=
  (RightLeibnizDerivation.equivSubmodule R A).trans <|
    equivSubmoduleKer (matVecEquiv b) (RightLeibnizDerivation.derivationSubmodule R A)
      (derivationSystemMatrix b) fun f ↦ by
        rw [mem_derivationSubmodule_iff_toMatrix b, LinearMap.mem_ker, Matrix.mulVecLin_apply,
          matVecEquiv_apply b]
        refine ⟨fun h ↦ funext fun ⟨i, j, t⟩ ↦ ?_, fun h i j t ↦ ?_⟩
        · have h' := h i j t
          simp only [Finset.sum_add_distrib] at h'
          simp [h']
        · have hv := congrFun h (i, j, t)
          rw [derivationSystemMatrix_mulVec b] at hv
          simpa [Finset.sum_add_distrib] using sub_eq_zero.mp hv

/-- Canonical `R`-linear equivalence identifying `RightLeibnizRightSlotAntiDerivation R A` with
`LinearMap.ker (rightSlotAntiDerivationSystemMatrix b).mulVecLin`. -/
noncomputable def rightSlotAntiDerivationEquivKer :
    RightLeibnizRightSlotAntiDerivation R A ≃ₗ[R]
      LinearMap.ker (rightSlotAntiDerivationSystemMatrix b).mulVecLin :=
  (RightLeibnizRightSlotAntiDerivation.equivSubmodule R A).trans <|
    equivSubmoduleKer (matVecEquiv b)
      (RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule R A)
      (rightSlotAntiDerivationSystemMatrix b) fun f ↦ by
        rw [mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b, LinearMap.mem_ker,
          Matrix.mulVecLin_apply, matVecEquiv_apply b]
        refine ⟨fun h ↦ funext fun ⟨i, j, t⟩ ↦ ?_, fun h i j t ↦ ?_⟩
        · have h' := h i j t
          simp only [Finset.sum_sub_distrib] at h'
          simp [h']
        · have hv := congrFun h (i, j, t)
          rw [rightSlotAntiDerivationSystemMatrix_mulVec b] at hv
          simpa [Finset.sum_sub_distrib] using sub_eq_zero.mp hv

/-- Canonical `R`-linear equivalence identifying `RightLeibnizLeftCompatBiderivation R A` with
`LinearMap.ker (leftCompatBiderivationSystemMatrix b).mulVecLin`. -/
noncomputable def leftCompatBiderivationEquivKer :
    RightLeibnizLeftCompatBiderivation R A ≃ₗ[R]
      LinearMap.ker (leftCompatBiderivationSystemMatrix b).mulVecLin := by
  let eMat2 : ((A →ₗ[R] A) × (A →ₗ[R] A)) ≃ₗ[R] (((ι × ι) ⊕ (ι × ι)) → R) :=
    (LinearEquiv.prodCongr (matVecEquiv b) (matVecEquiv b)).trans
      { toFun := fun p ↦ Sum.elim p.1 p.2
        invFun := fun v ↦ (fun pq ↦ v (Sum.inl pq), fun pq ↦ v (Sum.inr pq))
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ funext fun x ↦ by cases x <;> rfl
        map_add' := fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
        map_smul' := fun _ _ ↦ funext fun x ↦ by cases x <;> rfl }
  have hmulvec (f g : A →ₗ[R] A) :
      ((leftCompatBiderivationSystemMatrix b).mulVec (eMat2 (f, g))) =
        Sum.elim ((derivationSystemMatrix b).mulVec (matVecEquiv b f))
          (Sum.elim ((rightSlotAntiDerivationSystemMatrix b).mulVec (matVecEquiv b g))
            ((leftCompatBiderivationCompatMatrix b).mulVec (eMat2 (f, g)))) := by
    have he1 : ∀ x, eMat2 (f, g) (Sum.inl x) = matVecEquiv b f x := fun _ ↦ rfl
    have he2 : ∀ x, eMat2 (f, g) (Sum.inr x) = matVecEquiv b g x := fun _ ↦ rfl
    ext row
    rcases row with ijt | ijt | ijt <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, leftCompatBiderivationSystemMatrix,
        leftCompatBiderivationCompatMatrix, he1, he2]
  refine (RightLeibnizLeftCompatBiderivation.equivSubmodule R A).trans <|
    equivSubmoduleKer eMat2 (RightLeibnizLeftCompatBiderivation.biderivationSubmodule R A)
      (leftCompatBiderivationSystemMatrix b) fun p ↦ ?_
  rcases p with ⟨f, g⟩
  rw [RightLeibnizLeftCompatBiderivation.mem_biderivationSubmodule_iff]
  dsimp only
  rw [mem_derivationSubmodule_iff_toMatrix b, mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b,
    leftCompatBiderivation_compat_iff_toMatrix b, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    hmulvec]
  constructor
  · rintro ⟨hd, ha, hc⟩
    ext row
    rcases row with ⟨i, j, t⟩ | ⟨i, j, t⟩ | ⟨i, j, t⟩
    · have h' := hd i j t
      simp only [Finset.sum_add_distrib] at h'
      simp [matVecEquiv_apply b, h']
    · have h' := ha i j t
      simp only [Finset.sum_sub_distrib] at h'
      simp [matVecEquiv_apply b, h']
    · have he : eMat2 (f, g) = Sum.elim (fun pq : ι × ι ↦ LinearMap.toMatrix b b f pq.1 pq.2)
          (fun pq : ι × ι ↦ LinearMap.toMatrix b b g pq.1 pq.2) := rfl
      rw [he]
      simp [hc i j t]
  · intro h
    refine ⟨fun i j t ↦ ?_, fun i j t ↦ ?_, fun i j t ↦ ?_⟩
    · have hv := congrFun h (Sum.inl (i, j, t))
      simp only [Sum.elim_inl, Pi.zero_apply] at hv
      rw [matVecEquiv_apply b, derivationSystemMatrix_mulVec b] at hv
      simpa [Finset.sum_add_distrib] using sub_eq_zero.mp hv
    · have hv := congrFun h (Sum.inr (Sum.inl (i, j, t)))
      simp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply] at hv
      rw [matVecEquiv_apply b, rightSlotAntiDerivationSystemMatrix_mulVec b] at hv
      simpa [Finset.sum_sub_distrib] using sub_eq_zero.mp hv
    · have hv := congrFun h (Sum.inr (Sum.inr (i, j, t)))
      simp only [Sum.elim_inr, Pi.zero_apply] at hv
      have he : eMat2 (f, g) = Sum.elim (fun pq : ι × ι ↦ LinearMap.toMatrix b b f pq.1 pq.2)
          (fun pq : ι × ι ↦ LinearMap.toMatrix b b g pq.1 pq.2) := rfl
      rw [he, leftCompatBiderivationCompatMatrix_mulVec b] at hv
      exact sub_eq_zero.mp hv

end MatrixSystems

section FieldRanks

variable {K : Type u} {A : Type v} {ι : Type*} [Field K] [RightLeibnizRing A]
  [RightLeibnizAlgebra K A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)

private lemma finrank_ker_mulVecLin_eq_sub_rank {α β : Type*} [Fintype β] (M : Matrix α β K) :
    Module.finrank K (LinearMap.ker M.mulVecLin) = Fintype.card β - M.rank := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h
  omega

/-- Over a field `K`, the derivation dimension equals `(|ι|)² - rank (derivationSystemMatrix b)`. -/
theorem finrank_derivation_eq_sub_rank :
    Module.finrank K (RightLeibnizDerivation K A) =
      Fintype.card ι ^ 2 - (derivationSystemMatrix b).rank := by
  rw [(derivationEquivKer b).finrank_eq, finrank_ker_mulVecLin_eq_sub_rank, Fintype.card_prod, ← sq]

/-- Over a field `K`, the right-slot antiderivation dimension equals
`(|ι|)² - rank (rightSlotAntiDerivationSystemMatrix b)`. -/
theorem finrank_rightSlotAntiDerivation_eq_sub_rank :
    Module.finrank K (RightLeibnizRightSlotAntiDerivation K A) =
      Fintype.card ι ^ 2 - (rightSlotAntiDerivationSystemMatrix b).rank := by
  rw [(rightSlotAntiDerivationEquivKer b).finrank_eq, finrank_ker_mulVecLin_eq_sub_rank,
    Fintype.card_prod, ← sq]

/-- Over a field `K`, the left-compatible biderivation dimension equals
`2 * (|ι|)² - rank (leftCompatBiderivationSystemMatrix b)`. -/
theorem finrank_leftCompatBiderivation_eq_sub_rank :
    Module.finrank K (RightLeibnizLeftCompatBiderivation K A) =
      2 * Fintype.card ι ^ 2 - (leftCompatBiderivationSystemMatrix b).rank := by
  rw [(leftCompatBiderivationEquivKer b).finrank_eq, finrank_ker_mulVecLin_eq_sub_rank,
    Fintype.card_sum, Fintype.card_prod, ← two_mul, ← sq]

end FieldRanks

end RightLeibnizAlgebra

/-! ### Parametric matrix equivalences for concrete calculations -/

section ParametricEquivs

variable {R : Type u} {A : Type v} {ι : Type*} [CommRing R] [RightLeibnizRing A]
  [RightLeibnizAlgebra R A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)

/-- Builds `(Fin d → R) ≃ₗ[R] RightLeibnizDerivation R A` from a linear parameterization `P` of
derivation matrices and a coordinate-extraction section `cOf`. -/
noncomputable def RightLeibnizDerivation.equivFunOfMatrix {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R) (cOf : Matrix ι ι R → (Fin d → R))
    (hmem : ∀ c : Fin d → R, ∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * P c t k =
        ∑ k, (P c k i * RightLeibnizAlgebra.structureConstant b k j t +
          P c k j * RightLeibnizAlgebra.structureConstant b i k t))
    (hleft : ∀ c : Fin d → R, cOf (P c) = c)
    (hright : ∀ M : Matrix ι ι R, (∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * M t k =
        ∑ k, (M k i * RightLeibnizAlgebra.structureConstant b k j t +
          M k j * RightLeibnizAlgebra.structureConstant b i k t)) → P (cOf M) = M) :
    (Fin d → R) ≃ₗ[R] RightLeibnizDerivation R A where
  toFun c :=
    (RightLeibnizDerivation.equivSubmodule R A).symm
      ⟨Matrix.toLin b b (P c),
        (RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix b _).mpr (by
          simpa [LinearMap.toMatrix_toLin] using hmem c)⟩
  invFun D := cOf (LinearMap.toMatrix b b (D : A →ₗ[R] A))
  left_inv c := by simp [LinearMap.toMatrix_toLin, hleft c]
  right_inv D := RightLeibnizDerivation.ext fun x ↦ by
    have hD := (RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix b (D : A →ₗ[R] A)).mp
      D.leibniz'
    simp [hright _ hD]
  map_add' _ _ := RightLeibnizDerivation.ext fun _ ↦ by simp
  map_smul' _ _ := RightLeibnizDerivation.ext fun _ ↦ by simp

@[simp] theorem RightLeibnizDerivation.equivFunOfMatrix_toMatrix {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R) (cOf : Matrix ι ι R → (Fin d → R))
    (hmem hleft hright) (c : Fin d → R) :
    LinearMap.toMatrix b b
      ((RightLeibnizDerivation.equivFunOfMatrix b P cOf hmem hleft hright c :
        RightLeibnizDerivation R A) : A →ₗ[R] A) = P c := by
  change LinearMap.toMatrix b b
    (((RightLeibnizDerivation.equivSubmodule R A).symm ⟨Matrix.toLin b b (P c), _⟩ :
      RightLeibnizDerivation R A) : A →ₗ[R] A) = P c
  simp

/-- Builds `(Fin d → R) ≃ₗ[R] RightLeibnizRightSlotAntiDerivation R A` from a linear
parameterization `P` of antiderivation matrices and a coordinate-extraction section `cOf`. -/
noncomputable def RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R) (cOf : Matrix ι ι R → (Fin d → R))
    (hmem : ∀ c : Fin d → R, ∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * P c t k =
        ∑ k, (P c k j * RightLeibnizAlgebra.structureConstant b i k t -
          P c k i * RightLeibnizAlgebra.structureConstant b j k t))
    (hleft : ∀ c : Fin d → R, cOf (P c) = c)
    (hright : ∀ M : Matrix ι ι R, (∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * M t k =
        ∑ k, (M k j * RightLeibnizAlgebra.structureConstant b i k t -
          M k i * RightLeibnizAlgebra.structureConstant b j k t)) → P (cOf M) = M) :
    (Fin d → R) ≃ₗ[R] RightLeibnizRightSlotAntiDerivation R A where
  toFun c :=
    (RightLeibnizRightSlotAntiDerivation.equivSubmodule R A).symm
      ⟨Matrix.toLin b b (P c),
        (RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b _).mpr (by
          simpa [LinearMap.toMatrix_toLin] using hmem c)⟩
  invFun D := cOf (LinearMap.toMatrix b b (D : A →ₗ[R] A))
  left_inv c := by simp [LinearMap.toMatrix_toLin, hleft c]
  right_inv D := RightLeibnizRightSlotAntiDerivation.ext fun x ↦ by
    have hD := (RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b
      (D : A →ₗ[R] A)).mp D.antideriv'
    simp [hright _ hD]
  map_add' _ _ := RightLeibnizRightSlotAntiDerivation.ext fun _ ↦ by simp
  map_smul' _ _ := RightLeibnizRightSlotAntiDerivation.ext fun _ ↦ by simp

@[simp] theorem RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix_toMatrix {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R) (cOf : Matrix ι ι R → (Fin d → R))
    (hmem hleft hright) (c : Fin d → R) :
    LinearMap.toMatrix b b
      ((RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix b P cOf hmem hleft hright c :
        RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = P c := by
  change LinearMap.toMatrix b b
    (((RightLeibnizRightSlotAntiDerivation.equivSubmodule R A).symm
      ⟨Matrix.toLin b b (P c), _⟩ :
      RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = P c
  simp

/-- Builds `(Fin d → R) ≃ₗ[R] RightLeibnizLeftCompatBiderivation R A` from a linear
parameterization `P` of biderivation matrix pairs and a coordinate-extraction section `cOf`. -/
noncomputable def RightLeibnizLeftCompatBiderivation.equivFunOfMatrix {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R × Matrix ι ι R)
    (cOf : Matrix ι ι R × Matrix ι ι R → (Fin d → R))
    (hmemDeriv : ∀ c : Fin d → R, ∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * (P c).1 t k =
        ∑ k, ((P c).1 k i * RightLeibnizAlgebra.structureConstant b k j t +
          (P c).1 k j * RightLeibnizAlgebra.structureConstant b i k t))
    (hmemAnti : ∀ c : Fin d → R, ∀ i j t : ι,
      ∑ k, RightLeibnizAlgebra.structureConstant b i j k * (P c).2 t k =
        ∑ k, ((P c).2 k j * RightLeibnizAlgebra.structureConstant b i k t -
          (P c).2 k i * RightLeibnizAlgebra.structureConstant b j k t))
    (hmemCompat : ∀ c : Fin d → R, ∀ i j t : ι,
      ∑ k, (P c).1 k i * RightLeibnizAlgebra.structureConstant b k j t =
        ∑ k, (P c).2 k i * RightLeibnizAlgebra.structureConstant b k j t)
    (hleft : ∀ c : Fin d → R, cOf (P c) = c)
    (hright : ∀ p : Matrix ι ι R × Matrix ι ι R,
      (∀ i j t : ι,
        ∑ k, RightLeibnizAlgebra.structureConstant b i j k * p.1 t k =
          ∑ k, (p.1 k i * RightLeibnizAlgebra.structureConstant b k j t +
            p.1 k j * RightLeibnizAlgebra.structureConstant b i k t)) →
      (∀ i j t : ι,
        ∑ k, RightLeibnizAlgebra.structureConstant b i j k * p.2 t k =
          ∑ k, (p.2 k j * RightLeibnizAlgebra.structureConstant b i k t -
            p.2 k i * RightLeibnizAlgebra.structureConstant b j k t)) →
      (∀ i j t : ι,
        ∑ k, p.1 k i * RightLeibnizAlgebra.structureConstant b k j t =
          ∑ k, p.2 k i * RightLeibnizAlgebra.structureConstant b k j t) →
      P (cOf p) = p) :
    (Fin d → R) ≃ₗ[R] RightLeibnizLeftCompatBiderivation R A where
  toFun c :=
    (RightLeibnizLeftCompatBiderivation.equivSubmodule R A).symm
      ⟨(Matrix.toLin b b (P c).1, Matrix.toLin b b (P c).2),
        (RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix b _).mpr (by
          simpa [LinearMap.toMatrix_toLin] using hmemDeriv c),
        (RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b _).mpr (by
          simpa [LinearMap.toMatrix_toLin] using hmemAnti c),
        (RightLeibnizAlgebra.leftCompatBiderivation_compat_iff_toMatrix b _ _).mpr (by
          simpa [LinearMap.toMatrix_toLin] using hmemCompat c)⟩
  invFun bPair :=
    cOf (LinearMap.toMatrix b b (bPair.toDeriv : A →ₗ[R] A),
      LinearMap.toMatrix b b (bPair.toAntiDeriv : A →ₗ[R] A))
  left_inv c := by simp [LinearMap.toMatrix_toLin, hleft c]
  right_inv bPair := by
    have hd := (RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix b
      (bPair.toDeriv : A →ₗ[R] A)).mp bPair.toDeriv.leibniz'
    have ha := (RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix b
      (bPair.toAntiDeriv : A →ₗ[R] A)).mp bPair.toAntiDeriv.antideriv'
    have hc := (RightLeibnizAlgebra.leftCompatBiderivation_compat_iff_toMatrix b
      (bPair.toDeriv : A →ₗ[R] A) (bPair.toAntiDeriv : A →ₗ[R] A)).mp bPair.compat
    have hP := hright (LinearMap.toMatrix b b (bPair.toDeriv : A →ₗ[R] A),
      LinearMap.toMatrix b b (bPair.toAntiDeriv : A →ₗ[R] A)) hd ha hc
    ext x
    · simp [congrArg Prod.fst hP]
    · simp [congrArg Prod.snd hP]
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp

@[simp] theorem RightLeibnizLeftCompatBiderivation.equivFunOfMatrix_toMatrix_fst {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R × Matrix ι ι R)
    (cOf : Matrix ι ι R × Matrix ι ι R → (Fin d → R))
    (hmemDeriv hmemAnti hmemCompat hleft hright) (c : Fin d → R) :
    LinearMap.toMatrix b b
      (((RightLeibnizLeftCompatBiderivation.equivFunOfMatrix b P cOf hmemDeriv hmemAnti
        hmemCompat hleft hright c).toDeriv : RightLeibnizDerivation R A) : A →ₗ[R] A) =
      (P c).1 := by
  change LinearMap.toMatrix b b
    ((((RightLeibnizLeftCompatBiderivation.equivSubmodule R A).symm
      ⟨(Matrix.toLin b b (P c).1, Matrix.toLin b b (P c).2), _⟩).toDeriv :
        RightLeibnizDerivation R A) : A →ₗ[R] A) = (P c).1
  simp

@[simp] theorem RightLeibnizLeftCompatBiderivation.equivFunOfMatrix_toMatrix_snd {d : ℕ}
    (P : (Fin d → R) →ₗ[R] Matrix ι ι R × Matrix ι ι R)
    (cOf : Matrix ι ι R × Matrix ι ι R → (Fin d → R))
    (hmemDeriv hmemAnti hmemCompat hleft hright) (c : Fin d → R) :
    LinearMap.toMatrix b b
      (((RightLeibnizLeftCompatBiderivation.equivFunOfMatrix b P cOf hmemDeriv hmemAnti
        hmemCompat hleft hright c).toAntiDeriv :
        RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = (P c).2 := by
  change LinearMap.toMatrix b b
    ((((RightLeibnizLeftCompatBiderivation.equivSubmodule R A).symm
      ⟨(Matrix.toLin b b (P c).1, Matrix.toLin b b (P c).2), _⟩).toAntiDeriv :
        RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = (P c).2
  simp

end ParametricEquivs
